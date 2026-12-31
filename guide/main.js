/* Uniform-density Schwarzschild interior, M=1. The input to the
   reconstruction is b(t). The exact fields never enter its state. */
(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const size = byId('size'), shell = byId('shell');
  const star = byId('star'), plot = byId('plot');
  const pi = Math.PI;
  const fields = {
    p: ['Pressure', 'p / ε', 'pressure'],
    m: ['Enclosed mass', 'm / M', 'mass'],
    N: ['Clock rate', 'N', 'lapse']
  };
  let field = 'p';
  function model(R) {
    const a = 2/R, H = Math.sqrt(1-a);
    const depth = x => Math.log((1+Math.sqrt(1-a*x*x))/(x*(1+H)));
    function exact(x) {
      const h = Math.sqrt(1-a*x*x);
      return {p:(h-H)/(3*H-h), m:x**3, N:(3*H-h)/2};
    }
    function forcing(t) {
      const u = Math.exp(-t)/(1+H);
      const x = 2*u/(1+a*u*u);
      const h = (1-a*u*u)/(1+a*u*u);
      const v = a*x*x/(3*H-h);
      return v*v/(R*x*(3*H-h)/2);
    }
    // State is (B, dB/dt, log r). See Eqs. (26)–(28).
    function rate(t, [B,D]) {
      const b = forcing(t);
      return [D,B+2*b,Math.sqrt(b/B)-D/B];
    }
    function solve(x) {
      const t = depth(x), n = Math.ceil(220*t)+1, dt = t/n;
      const B0 = 1/(R*H);
      let state = [B0,(H+B0)*B0,Math.log(R)];
      for (let j=0;j<n;j++) {
        const s = j*dt;
        const add = (k,h) => state.map((v,i)=>v+h*k[i]);
        const k1=rate(s,state), k2=rate(s+dt/2,add(k1,dt/2));
        const k3=rate(s+dt/2,add(k2,dt/2)), k4=rate(s+dt,add(k3,dt));
        state = state.map((v,i)=>v+dt/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]));
      }
      const [B,D,logr] = state, r = Math.exp(logr), A = D/B;
      const v = Math.sqrt(forcing(t)/B), h = A-v;
      return {t, p:(A*A-v*v-1)*R**3/(6*r*r), m:r*(1-h*h)/2, N:1/(r*B)};
    }
    return {exact,solve};
  }

  // Color follows local p/p_c. A repeatable texture makes the section legible
  // without encoding any structure in the uniform matter density.
  const base = document.createElement('canvas');
  base.width=star.width; base.height=star.height;
  const colors = [[42,121,139],[61,158,160],[129,189,164],[251,177,106],[253,210,134],[255,243,203]];
  function paint(reference) {
    const c=base.getContext('2d'), n=base.width, r=n*.433;
    c.clearRect(0,0,n,n);
    const image=c.createImageData(n,n), pc=reference(0).p;
    let seed=217;
    function jitter() {seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296-.5;}
    for (let y=0;y<n;y++) for(let x=0;x<n;x++) {
      const d=Math.hypot(x-n/2,y-n/2)/r;
      if(d>1) continue;
      const a=Math.min(4.99999,Math.max(0,reference(d).p/pc*5));
      const i=Math.floor(a), f=a-i, dust=23*jitter()+7*jitter();
      const p=4*(y*n+x);
      for(let j=0;j<3;j++) image.data[p+j]=(1-f)*colors[i][j]+f*colors[i+1][j]+dust;
      image.data[p+3]=255;
    }
    c.putImageData(image,0,0);
    c.strokeStyle='rgba(12,54,60,.18)'; c.lineWidth=1.7;
    for(let i=1;i<=9;i++) {
      c.beginPath(); c.arc(n/2,n/2,r*i/10,0,2*pi); c.stroke();
    }
    c.lineWidth=3; c.strokeStyle='#c1e6d5';
    c.beginPath(); c.arc(n/2,n/2,r,0,2*pi); c.stroke();
  }
  function drawShell(x) {
    const c=star.getContext('2d'), n=star.width, r=n*.433;
    c.clearRect(0,0,n,n); c.drawImage(base,0,0);
    c.save(); c.translate(n/2,n/2);
    c.strokeStyle='#112d38'; c.lineWidth=5;
    c.beginPath(); c.arc(0,0,r*x,0,2*pi); c.stroke();
    c.setLineDash([8,10]); c.lineWidth=3;
    c.beginPath(); c.moveTo(0,0); c.lineTo(r,0); c.stroke();
    c.setLineDash([]);
    for(const [a,s] of [[0,7],[x*r,13]]) {
      c.beginPath(); c.arc(a,0,s,0,2*pi); c.fillStyle='#112d38'; c.fill();
      c.strokeStyle='white'; c.lineWidth=3; c.stroke();
    }
    c.restore();
  }

  function chart(reference,x,y) {
    const ceiling = field==='p'?reference(0).p:1;
    const px = v=>43+v*245, py=v=>223-176*v/ceiling;
    const fmt=v=>Math.abs(v)<.0000001?'0':v.toFixed(2);
    const pts=Array.from({length:201},(_,i)=>px(i/200)+','+py(reference(i/200)[field]));
    let grid='';
    for (const t of [0,.5,1]) {
      grid+='<path stroke="#52717a" stroke-dasharray="3 4" d="M43 '+py(ceiling*t)+'H288"/>'+
        '<text x="35" y="'+(py(ceiling*t)+4)+'" text-anchor="end">'+fmt(ceiling*t)+'</text>';
      grid+='<text x="'+px(t)+'" y="244" text-anchor="middle">'+t+'</text>';
    }
    plot.innerHTML='<text x="43" y="23" class="cap">'+fields[field][1]+'</text>'+grid+
      '<polygon points="43,223 '+pts.join(' ')+' 288,223" fill="url(#wash)"/>'+
      '<polyline points="'+pts.join(' ')+'" fill="none" stroke="#f8be80" stroke-width="2.7"/>'+
      '<path stroke="#def9f3" stroke-dasharray="3 3" d="M'+px(x)+' '+py(y)+'V223"/>'+
      '<circle cx="'+px(x)+'" cy="'+py(y)+'" r="5.6" fill="#112d38" stroke="white" stroke-width="2.3"/>'+
      '<text x="166" y="272" text-anchor="middle">Fraction of radius  r / R</text>';
    byId('curve-title').textContent=fields[field][0]+' as a function of radius';
    byId('curve-desc').textContent='Exact curve and reconstructed point at '+x.toFixed(2)+' of the radius, value '+y.toFixed(5)+'.';
  }

  let profile, oldR;
  function update() {
    const R=Number(size.value), x=Number(shell.value)/100;
    if (R!==oldR) {profile=model(R);paint(profile.exact);oldR=R;}
    const v=profile.solve(x), check=profile.exact(x);
    byId('size-out').textContent=R.toFixed(2);
    byId('shell-out').textContent=x.toFixed(3);
    shell.setAttribute('aria-valuetext',Math.round(x*100)+' percent of radius');
    byId('depth').textContent=v.t.toFixed(4);
    for(const [key,[,,id]] of Object.entries(fields)) {
      byId(id).textContent=(Math.abs(v[key])<1e-10?0:v[key]).toFixed(5);
      byId(id).parentNode.classList.toggle('on',key===field);
    }
    drawShell(x); chart(profile.exact,x,v[field]);
    byId('formula').textContent=fields[field][0]+' check';
    byId('compare').textContent='Exact '+check[field].toFixed(6)+'  ·  Recovered '+(Math.abs(v[field])<1e-10?0:v[field]).toFixed(6);
    byId('error').textContent='Absolute error  '+Math.abs(check[field]-v[field]).toExponential(2);
  }
  function choose(key) {
    field=key;
    for (const b of document.querySelectorAll('[data-field]')) b.setAttribute('aria-pressed',String(b.dataset.field===key));
    update();
  }
  for(const b of document.querySelectorAll('[data-field]')) b.onclick=()=>choose(b.dataset.field);
  for(const input of [size,shell]) input.oninput=update;
  byId('reset').onclick=()=>{size.value=4;shell.value=65;choose('p');};
  function point(ev) {
    const rect=star.getBoundingClientRect();
    const d=Math.hypot((ev.clientX-rect.left)/rect.width-.5,(ev.clientY-rect.top)/rect.height-.5);
    shell.value=Math.round(d*100/.433); update();
  }
  star.onclick=point;
  byId('profile').onclick=e=>{
    const loc=new DOMPoint(e.clientX,e.clientY).matrixTransform(e.currentTarget.getScreenCTM().inverse());
    shell.value=Math.round((loc.x-43)/2.45); update();
  };
  // Table I is a separate calculation at R/M = 4.
  const table={35:[1.025526,1.049256],70:[1.042487,1.024576],140:[1.053537,1.012276],240:[1.059100,1.007158],limit:[Math.acosh(3)-Math.LN2,1]};
  function estimate(l) {
    const [b,c]=table[l], R=1+Math.cosh(b+Math.LN2), x=21+347*(R-3.85)/.15;
    for(const btn of document.querySelectorAll('[data-l]')) btn.setAttribute('aria-pressed',String(btn.dataset.l===l));
    byId('rate-label').textContent=l==='limit'?'Limiting rate':'Log rate at ℓ = '+l;
    byId('rate').textContent=b.toFixed(6);
    byId('inferred').textContent=R.toFixed(4)+' M';
    byId('bias').textContent=l==='limit'?'Exact radius':((4-R)*25).toFixed(2)+'% below 4M';
    byId('gauge').innerHTML='<path d="M21 25H368" stroke="#cbdbd7" stroke-width="7" stroke-linecap="round"/>'+
      '<path d="M21 25H'+x+'" stroke="#007278" stroke-width="7" stroke-linecap="round"/>'+
      '<path d="M368 10V39" stroke="#ad481d" stroke-width="2"/><circle cx="'+x+'" cy="25" r="7" fill="#112d38" stroke="white" stroke-width="2"/>'+
      [3.85,3.90,3.95,4].map((a,i)=>'<text text-anchor="middle" x="'+(21+347*i/3)+'" y="59">'+a.toFixed(2)+'</text>').join('');
    byId('prefactor').textContent='The scaled prefactor in the last column of Table I '+(l==='limit'?'tends to 1.':'is '+c.toFixed(6)+'. Its limit is 1.');
  }
  for(const b of document.querySelectorAll('[data-l]')) b.onclick=()=>estimate(b.dataset.l);
  update(); estimate('35');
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
