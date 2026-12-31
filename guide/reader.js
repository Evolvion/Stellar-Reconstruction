/* Offline review. Neither notes nor email drafts are sent by this page. */
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const papers = JSON.parse($('explanations').textContent), ids = Object.keys(papers);
  const key = 'stellar-reconstruction:article-notes:v1';
  const mobile = window.matchMedia('(max-width: 940px)');
  const toc = [...document.querySelectorAll('.contents a')];
  let selected, lastFocus, timer, notes = Object.create(null), durable = true;
  let mailID, inMemory = '';
  try {
    const saved = JSON.parse(localStorage.getItem(key) || '{}');
    for (const [id, value] of Object.entries(saved)) {
      if (/^[\w-]+$/.test(id) && typeof value === 'string') notes[id] = value;
    }
  } catch { durable = false; }

  function toast(message) {
    $('toast').textContent = message;
    $('toast').hidden = false;
    clearTimeout(timer);
    timer = setTimeout(() => { $('toast').hidden = true; }, 2450);
  }
  function link(label, url, box = $('related')) {
    const a = document.createElement('a');
    a.textContent = label;
    a.href = url;
    box.append(a);
    return a;
  }
  function path(id) {
    return location.protocol === 'file:' ? 'letter.html#'+id : new URL('#'+id,location.href).href;
  }
  function remember(id) {
    try { history.replaceState(null, '', '#'+id); } catch { /* Local previews may restrict history. */ }
  }
  function updateNotes() {
    const n = Object.keys(notes).length;
    $('count').textContent = n;
    document.querySelectorAll('.export').forEach(button => {button.disabled = !n;});
    if (!durable) $('storage').textContent = 'Browser storage unavailable. Export notes before leaving this page.';
    $('status').textContent = durable ?
      (notes[selected] ? 'Saved privately in this browser.' : 'Only visible in this browser. Export to keep a copy.') :
      'Session only. Export before leaving this page.';
  }
  function storeNote() {
    if (!selected) return;
    if ($('note').value.trim()) notes[selected] = $('note').value;
    else delete notes[selected];
    $(selected).classList.toggle('saved', !!notes[selected]);
    try { localStorage.setItem(key,JSON.stringify(notes)); durable = true; }
    catch { durable = false; }
    updateNotes();
  }

  function openPassage(id, scroll=false, changeURL=true) {
    if (!Object.hasOwn(papers, id)) return;
    if (selected) $(selected).classList.remove('selected');
    selected = id;
    const item = papers[id], element = $(id), pos = ids.indexOf(id);
    element.classList.add('selected');
    $('inspector').classList.add('open');
    $('intro').hidden = true; $('panel').hidden = false;
    $('location').textContent = item.label; $('location').href = '#'+id;
    $('about').textContent = item.title;
    $('explain').textContent = item.note;
    $('related').replaceChildren();
    if (item.next) link(item.next[1]+' →', '#'+item.next[0]);
    if (item.direct) link('Lean · '+item.direct[1], 'lean.html#'+item.direct[0]);
    else if (item.module) link('Related Lean · '+item.module, 'lean.html#'+item.module);
    if (item.demo) link('Interactive example →', 'index.html#'+item.demo);
    if (item.page) link('PDF · page '+item.page, 'Stellar-Reconstruction.pdf#page='+item.page);
    if (!$('related').children.length) link('Proof guide →','index.html#proof');
    $('note').value = notes[id] || '';
    updateNotes();
    $('prev').disabled = pos===0; $('next').disabled = pos===ids.length-1;
    $('inspector').scrollTop = 0;
    if (changeURL) remember(id);
    if (scroll || (mobile.matches && element.getBoundingClientRect().bottom > innerHeight*.42)) {
      element.scrollIntoView({block:mobile.matches?'start':'center'});
    }
  }

  function closePanel(focus=false, reset=true) {
    if (!selected) return;
    $(selected).classList.remove('selected');
    if (reset) remember(papers[selected].section);
    selected = undefined;
    $('inspector').classList.remove('open');
    $('intro').hidden = false; $('panel').hidden = true;
    if (focus && lastFocus) lastFocus.focus({preventScroll:true});
  }
  function route() {
    const id = location.hash.slice(1);
    if (Object.hasOwn(papers,id) && id!=='abstract') openPassage(id,false,false);
    else closePanel(false,false);
  }
  $('note').addEventListener('input',storeNote);
  $('prev').onclick = () => openPassage(ids[ids.indexOf(selected)-1],true);
  $('next').onclick = () => openPassage(ids[ids.indexOf(selected)+1],true);
  $('close').onclick = () => closePanel(true);
  $('location').onclick = e => { e.preventDefault(); $(selected).scrollIntoView({block:'start'}); };
  document.querySelector('article').addEventListener('click',event => {
    const node = event.target.closest('.passage');
    if (!node || event.target.closest('a') || (window.getSelection()?.toString() && !event.target.closest('button'))) return;
    lastFocus = node.querySelector('.annotate');
    openPassage(node.id);
    if (event.detail === 0) $('close').focus({preventScroll:true});
  });
  document.addEventListener('keydown',e => {
    if (e.key==='Escape' && !document.querySelector('dialog[open]')) closePanel(true);
  });
  window.addEventListener('hashchange', route);
  $('jump').onchange = e => {
    const target = e.target.value;
    location.hash = target;
    if ($(target)) $(target).scrollIntoView({block:'start'});
    if (Object.hasOwn(papers,target) && target !== 'abstract') openPassage(target);
    else closePanel(false,false);
  };
  document.querySelectorAll('.dismiss').forEach(btn => btn.onclick = () => btn.closest('dialog').close());
  const orderedNotes = () => Object.keys(notes).sort((a,b) => ids.indexOf(a)-ids.indexOf(b));
  function describe(id) {
    const p = papers[id];
    return p ? p.label+' — '+p.title : 'Earlier draft · '+id;
  }
  $('all').onclick=() => {
    const area = $('entries');
    area.replaceChildren();
    if (!orderedNotes().length) area.textContent = 'Select a passage and write a note to start your review.';
    orderedNotes().forEach(id => {
      const row = document.createElement('section');
      if (Object.hasOwn(papers,id)) link(describe(id),'#'+id,row).onclick = e => {
        e.preventDefault(); $('notebook').close(); openPassage(id,true);
      };
      else row.textContent = describe(id);
      const note = document.createElement('p'); note.textContent=notes[id];
      row.append(note); area.append(row);
    });
    $('notebook').showModal();
  };
  document.querySelectorAll('.export').forEach(btn => btn.onclick = () => {
    const body = ['# '+$('paper-title').textContent, document.querySelector('.heading .small').textContent, 'Private review notes'];
    for (const id of orderedNotes()) body.push('## '+describe(id), path(id), notes[id]);
    const url = URL.createObjectURL(new Blob([body.join('\n\n')+'\n'], {type:'text/markdown;charset=utf-8'}));
    const a=document.createElement('a');
    a.href=url; a.download='stellar-reconstruction-notes.md';
    document.body.append(a); a.click(); a.remove(); setTimeout(()=>URL.revokeObjectURL(url),2000);
  });

  async function copy(value) {
    try { await navigator.clipboard.writeText(value); return true; }
    catch {
      const tmp = document.createElement('textarea');
      tmp.value = value; tmp.style.cssText='position:fixed;top:0;left:-5000px';
      (document.querySelector('dialog[open]') || document.body).append(tmp);
      tmp.select();
      let done=false;
      try { done=document.execCommand('copy'); } finally { tmp.remove(); }
      return done;
    }
  }
  $('copy').onclick = async () => {
    const ok=await copy(path(selected));
    toast(ok ? (location.protocol==='file:'?'Local link copied for this computer.':'Passage link copied.') : 'Copy the address from the location bar.');
  };
  function emailParts() {
    const item=papers[mailID];
    const to=$('recipient').textContent;
    const subject='Stellar reconstruction · '+item.label;
    const passage=describe(mailID)+(item.page?' (PDF p. '+item.page+')':'');
    const body=$('message').value.trim()+'\n\n'+$('paper-title').textContent+'\n'+passage+'\n'+path(mailID);
    return {to,subject,body};
  }
  function updateMail() {
    const {to,subject,body}=emailParts();
    const href='mailto:'+to+'?subject='+encodeURIComponent(subject)+'&body='+encodeURIComponent(body);
    const valid=!!$('message').value.trim();
    const long=href.length>1950;
    if(valid && !long) $('send').href=href;
    else $('send').removeAttribute('href');
    $('send').setAttribute('aria-disabled',String(!valid||long));
    $('copy-draft').disabled=!valid;
    $('draft-status').textContent=long?'For a longer comment, copy the email and paste it into your mail app.':'';
  }
  $('compose').onclick=() => {
    if(mailID!==selected) inMemory='';
    mailID=selected;
    $('email-context').textContent=describe(mailID);
    $('message').value=inMemory;
    $('insert').hidden=!notes[mailID];
    updateMail(); $('composer').showModal(); $('message').focus();
  };
  $('composer').addEventListener('close',()=>{inMemory=$('message').value;});
  $('message').oninput=updateMail;
  $('insert').onclick=()=> {
    const message=$('message');
    message.value += (message.value?'\n':'')+notes[mailID];
    updateMail(); message.focus();
  };
  $('copy-draft').onclick=async () => {
    const {to,subject,body}=emailParts();
    $('draft-status').textContent=await copy('To: '+to+'\nSubject: '+subject+'\n\n'+body) ?
      'Email copied. Nothing has been sent.' : 'Copy the text from the message field.';
  };
  function progress() {
    const extent=document.documentElement.scrollHeight-innerHeight;
    $('progress').style.width=100*Math.min(1,Math.max(0,scrollY/Math.max(1,extent)))+'%';
    let active=toc[0];
    for(const a of toc) if($(a.hash.slice(1)).getBoundingClientRect().top<=115) active=a;
    for(const a of toc) {
      if(a===active) a.setAttribute('aria-current','location');
      else a.removeAttribute('aria-current');
    }
    if(document.activeElement!==$('jump')) $('jump').value=active.hash.slice(1);
  }
  for(const id of ids) if(notes[id]) $(id).classList.add('saved');
  // The number stays visible while long formulae scroll within their column.
  // Prefer a small size reduction if the entire formula will fit that way.
  const displays = document.querySelectorAll('.display');
  function layoutMath() {
    for (const d of displays) d.style.removeProperty('font-size');
    const fit = Array.from(displays, d => d.clientWidth / d.scrollWidth);
    displays.forEach((d,i)=> {
      if (fit[i]<1 && fit[i]>.83) d.style.fontSize=(fit[i]-.012)+'em';
    });
    const extra = Array.from(displays,d=>d.scrollWidth>d.clientWidth+1);
    displays.forEach((d,i)=> {
      d.closest('.passage').classList.toggle('wide',extra[i]);
      d.tabIndex=extra[i]?0:-1;
    });
  }
  let layoutScheduled;
  function fitWhenReady() {
    cancelAnimationFrame(layoutScheduled);
    layoutScheduled=requestAnimationFrame(layoutMath);
  }
  window.addEventListener('resize',fitWhenReady);
  document.fonts.ready.then(fitWhenReady);
  layoutMath();
  updateNotes(); route(); progress();
  window.addEventListener('load',progress);
  window.addEventListener('scroll',progress,{passive:true});
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=8d55e62facca'
  js.src = 'guide/evolvion.js?v=8d55e62facca'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
