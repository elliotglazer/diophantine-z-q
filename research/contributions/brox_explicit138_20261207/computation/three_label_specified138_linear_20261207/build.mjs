// Standalone exact builder; uses only Node.js standard library.
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
const here=path.dirname(fileURLToPath(import.meta.url));
function transform(old){
  if(old.variables!==140||old.residuals.length!==118)throw Error("wrong parent");
  const del=new Set(["cover_square","scaled_slope_correction"]),ren={inner_weight:"inner_inv_weight",inner_root:"inner_scaled_root",scaled_correction:"linear_correction",scaled_inv_weight:"outer_linear_inv"};
  const coordinates=old.coordinates.filter(v=>!del.has(v)).map(v=>ren[v]||v);
  const idx=new Map(coordinates.map((v,i)=>[v,i+1]));
  const z="cover",M="inner_inv_weight",Z="outer_cover",v="inner_scaled_root",S="linear_correction",Q="outer_linear_inv",c="x155";
  const removed=new Set(["joint.cover_square","tower.slope_correction"]);
  const replacements=new Map([
    ["tower.inner",[[16,[z,M]],[-25,[M]],[-16,[z,z]],[16,[z]]]],
    ["tower.inner_root",[[1,[M,Z]],[-1,[v,v]]]],
    ["tower.correction",[[16,[S]],[-25,[]],[-16,[Z,z]],[16,[z]],[9,[Z]]]],
    ["tower.outer_inv_weight",[[16,[Z,Q]],[-25,[Q]],[-16,[Z,Z]],[16,[Z]]]],
    ["tower.common_weight",[[1,[c,Q]],[-1,[S,S]]]]
  ]);
  const cmp=(a,b)=>{if(a.parameterPower!==b.parameterPower)return a.parameterPower-b.parameterPower;for(let i=0;i<Math.min(a.monomial.length,b.monomial.length);i++)if(a.monomial[i]!==b.monomial[i])return a.monomial[i]-b.monomial[i];return a.monomial.length-b.monomial.length};
  const residuals=old.residuals.filter(row=>!removed.has(row.name)).map(row=>{
    let terms=replacements.has(row.name)?replacements.get(row.name).map(([v,names])=>({parameterPower:0,monomial:names.map(n=>idx.get(n)).sort((a,b)=>a-b),coefficient:String(v)})):row.terms.map(t=>({...t,monomial:t.monomial.map(i=>{let v=old.coordinates[i-1];if(del.has(v))throw Error("unreplaced dependency "+v);return idx.get(ren[v]||v)}).sort((a,b)=>a-b)}));
    terms.sort(cmp); if(terms.some(t=>t.monomial.length>2||t.monomial.some(i=>!i)))throw Error("bad row "+row.name);
    return {name:row.name,terms}
  });
  if(coordinates.length!==138||residuals.length!==116||coordinates[0]!=="x1")throw Error("count");
  return {variables:138,input:1,parameter:"C=193^82",coordinates,residuals}
}

function specialize(t,N=10,A=1,B=20,u=27){
 const p=193n,C=p**BigInt(N),q=Math.max(4*A,4*B-2*u-2*N,0);
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 const rows=t.residuals.map(row=>{
  const terms=row.terms.map(term=>{
   const m=term.monomial;
   let c=BigInt(term.coefficient)*C**BigInt(term.parameterPower),e=0;
   if(row.name.startsWith("zquot.")&&m.some(i=>i===56||i===57))e+=u;
   if(row.name.startsWith("eqquot.")){
    const shift=Math.max(12-N,0);
    e+=shift+(term.parameterPower===1?-12:0);
   }
   if(row.name.startsWith("inputerror.")){
     const k=45441143n*p**7n;
     if(c===17540281198n)c=2n*k;else if(c===-17540281198n)c=-2n*k;else if(c===-8770288055n)c=-147456n-k;
   }
   if(row.name.startsWith("ScW.")){
    e+=q;
    if(m.includes(98))e-=4*A;
    if(m.some(i=>i===56||i===57))e+=2*u-4*B;
   }
   if(e<0){const d=p**BigInt(-e);if(c%d!==0n)throw Error("nonintegral "+row.name);c/=d}else c*=p**BigInt(e);
   return {...term,parameterPower:0,coefficient:String(c)};
  });
  const g=terms.reduce((g,t)=>gcd(g,BigInt(t.coefficient)),0n);
  return {...row,terms:terms.map(t=>({...t,coefficient:String(BigInt(t.coefficient)/g)}))};
 });
 return {...t,parameter:"C=193^"+N+"; gamma tag 7; f amplification "+A+"; Z amplification "+B+"; Z register exponent "+u,residuals:rows};
}

function expand(t,N){const p=new Map(),C=193n**BigInt(N);for(const row of t.residuals)for(const a of row.terms)for(const b of row.terms){const k=[...a.monomial,...b.monomial].sort((a,b)=>a-b).join(","),v=BigInt(a.coefficient)*BigInt(b.coefficient)*C**BigInt(a.parameterPower+b.parameterPower);p.set(k,(p.get(k)||0n)+v)}return new Map([...p].filter(x=>x[1]!==0n))}

function serialize(poly){let rows=[...poly].map(([k,v])=>[k===""?[]:k.split(",").map(Number),v]);rows.sort(([a],[b])=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length});return rows.map(([m,c],i)=>{let factors=[],j=0;while(j<m.length){let k=j+1;while(k<m.length&&m[k]===m[j])k++;factors.push("x"+m[j]+(k-j===1?"":"^"+(k-j)));j=k}let a=c<0n?-c:c;if(a!==1n||!factors.length)factors.unshift(String(a));return(c<0n?"-":i?"+":"")+factors.join("*")}).join("")}

function census(t,N,body){let p=expand(t,N),support=new Set(),degree=0,bits=0;for(let [k,v] of p){const m=k.split(",").filter(Boolean).map(Number);m.forEach(i=>support.add(i));degree=Math.max(degree,m.length);bits=Math.max(bits,(v<0n?-v:v).toString(2).length)}if(degree!==4||support.size!==t.variables||p.get("1,1,1,1")!==1n)throw Error("degree or content");return{total_variables:t.variables,residuals:t.residuals.length,exponent:N,degree,monomials:p.size,coefficient_bits:bits,bytes:body.length,content:1,full_support:true}}
const old=JSON.parse(fs.readFileSync(path.join(here,'../three_label_specified140_20261207/system.json'),'utf8'));
if(serialize(expand(old,82))!==fs.readFileSync(path.join(here,'../three_label_specified140_20261207/expanded-specified.txt'),'utf8'))throw Error('parent expansion mismatch');
const table=specialize(transform(old)),body=serialize(expand(table,10)),stats=census(table,10,body);
const receipt={...stats,sha256_expanded:createHash('sha256').update(body,'ascii').digest('hex')};
const files={'system.json':JSON.stringify(table)+'\n','expanded-specified.txt':body,'census.json':JSON.stringify(receipt,null,2)+'\n'};
for(const [name,content] of Object.entries(files)){let p=path.join(here,name);if(process.argv.includes('--refresh'))fs.writeFileSync(p,content);else if(fs.readFileSync(p,'utf8')!==content)throw Error('mismatch: '+name)}
console.log(JSON.stringify(receipt));
