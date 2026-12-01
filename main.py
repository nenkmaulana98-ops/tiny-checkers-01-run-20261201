import http.client as c,json as j,os
F='abcdefgh'
N=[];P=[];VM=[];VK=[]
for s in range(32):
 r=s//4;f=2*(s%4)+(r&1);a=[];b=[];u=abs(2*f-7)
 for d,e in((1,1),(1,-1),(-1,1),(-1,-1)):
  x=r+d;y=f+e
  if 0<=x<8 and 0<=y<8:
   t=x*4+(y-(x&1))//2;a.append(t)
   x2=r+2*d;y2=f+2*e
   if 0<=x2<8 and 0<=y2<8:b.append((t,x2*4+(y2-(x2&1))//2,d))
 N.append(a);P.append(b);VM.append(6*r+6-u);VK.append(12-u-abs(2*r-7))
def V(B,W,K,d):
 s=0;b=B|W
 while b:
  x=b&-b;q=x.bit_length()-1;b^=x
  v=1 if(B>>q)&1 else -1
  s+=v*(300+VK[q]if(K>>q)&1 else 100+(VM[q]if v>0 else VM[31-q]))
 return s if d<1 else -s
def C(s,B,W,K,d,cp,fm,out):
 E=W if d==0 else B;O=B|W;k=(K>>s)&1;fw=1 if d==0 else -1;f=0
 for o,l,dr in P[s]:
  if(k or dr==fw)and(E>>o)&1 and not(O>>l)&1:
   f=1
   if d==0:B2=B&~(1<<s)|(1<<l);W2=W&~(1<<o)
   else:W2=W&~(1<<s)|(1<<l);B2=B&~(1<<o)
   K2=K&~(1<<o)
   if k:C(l,B2,W2,K2&~(1<<s)|(1<<l),d,cp|(1<<o),fm,out)
   elif(d==0 and l>=28)or(d==1 and l<4):out.append(fm|(l<<5)|((cp|(1<<o))<<10))
   else:C(l,B2,W2,K2,d,cp|(1<<o),fm,out)
 if not f and cp:out.append(fm|(s<<5)|(cp<<10))
def Q(B,W,K,d):
 O=B|W;mv=[];b=B if d==0 else W
 while b:
  x=b&-b;q=x.bit_length()-1;b^=x;k=(K>>q)&1;fw=1 if d==0 else -1
  for t in N[q]:
   if(k or(t//4)-(q//4)==fw)and not(O>>t)&1:mv.append(q|(t<<5))
 return mv
def G(B,W,K,d):
 cp=[];b=B if d==0 else W
 while b:
  x=b&-b;q=x.bit_length()-1;b^=x;C(q,B,W,K,d,0,q,cp)
 return cp
def gen(B,W,K,d):
 return G(B,W,K,d)or Q(B,W,K,d)
def do(B,W,K,d,m):
 f=m&31;t=(m>>5)&31;cp=m>>10
 if d==0:B=B&~(1<<f)|(1<<t);W&=~cp
 else:W=W&~(1<<f)|(1<<t);B&=~cp
 K&=~cp
 K=K&~(1<<f)|(1<<t)if(K>>f)&1 else K|(1<<t)if(d==0 and t>=28)or(d==1 and t<4)else K
 return B,W,K
def parse(p):
 a,b,q=p.split();B=W=K=0
 for i,ch in enumerate(a):
  if ch!='.':
   v=1<<i
   if ch in'bB':B|=v
   else:W|=v
   if ch in'BW':K|=v
 return B,W,K,1-(b=='b'),int(q)
def T(q):
 return F[q%4*2+q//4%2]+str(q//4+1)
def path_of(B,W,K,d,m):
 f=m&31;t=(m>>5)&31;cap=m>>10
 if not cap:return [f,t]
 kg=(K>>f)&1;fw=1 if d==0 else -1;O=(B|W)&~cap&~(1<<f)
 def rc(q,rem,pth):
  if q==t and not rem:return pth
  for o,l,dr in P[q]:
   if(kg or dr==fw)and(rem>>o)&1 and not(O>>l)&1:
    if r:=rc(l,rem&~(1<<o),pth+[l]):return r
  return None
 return rc(f,cap,[f])
class Z(Exception):pass
TT={};HS=[0]*1024;ND=12000;nn=0
def S(B,W,K,d,al,be,pl):
 global nn;nn+=1
 if nn>ND:raise Z
 v=V(B,W,K,d)
 if v>=be:return be
 if v>al:al=v
 cp=G(B,W,K,d)
 if cp:
  cp.sort(key=lambda m:-(m>>10).bit_count())
  for m in cp:
   B2,W2,K2=do(B,W,K,d,m)
   v=-S(B2,W2,K2,1-d,-be,-al,pl+1)
   if v>al:al=v
   if al>=be:return be
 elif not Q(B,W,K,d):return -100000+pl
 return al
def R(B,W,K,d,dp,al,be,pl):
 global nn;nn+=1
 if nn>ND:raise Z
 if dp<=0:return S(B,W,K,d,al,be,pl)
 ky=B|W<<32|K<<64|d<<96;e=TT.get(ky)
 if e and e[0]>=dp and(e[1]>=be if e[2]==1 else e[1]<=al if e[2]==2 else 1):return e[1]
 tm=e[3]if e else 0
 ms=gen(B,W,K,d)
 if not ms:return -100000+pl
 ms.sort(key=lambda m:(m!=tm,-(m>>10).bit_count(),-HS[m&1023]))
 bs=-1000000;bm=ms[0];a0=al
 for m in ms:
  B2,W2,K2=do(B,W,K,d,m)
  v=-R(B2,W2,K2,1-d,dp-1,-be,-al,pl+1)
  if v>bs:bs=v;bm=m
  if v>al:al=v
  if al>=be:HS[m&1023]+=dp*dp;break
 fl=0
 if bs<=a0:fl=2
 elif bs>=be:fl=1
 TT[ky]=(dp,bs,fl,bm)
 return bs
def H(B,W,K,d,ms):
 global nn
 if len(ms)==1:return ms[0]
 bm=ms[0];ky=B|W<<32|K<<64|d<<96
 for dp in range(1,40):
  nn=0
  try:
   R(B,W,K,d,dp,-100000,100000,0)
   bm=TT[ky][3]
  except Z:break
 return bm
H0=os.getenv('MAKEFUN_ENV_URL')[7:].split(':');n=c.HTTPConnection(H0[0],int(H0[1]))
def post(a,b):
 global n
 for _ in(0,1):
  try:
   n.request('POST',a,body=j.dumps(b),headers={'Content-Type':'application/json'})
   return j.loads(n.getresponse().read())
  except Exception:n=c.HTTPConnection(H0[0],int(H0[1]))
while True:
 g=post('/game',{})
 if g.get('status')=='done':break
 TT.clear()
 while g.get('status')=='your_move':
  B,W,K,d,q=parse(g['position'])
  ms=gen(B,W,K,d)
  ph=path_of(B,W,K,d,H(B,W,K,d,ms))if ms else 0
  mv=''.join(map(T,ph))if ph else g['legal_moves'][0]
  g=post('/move',{'game':g['game'],'move':mv})
