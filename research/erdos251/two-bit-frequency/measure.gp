\\ Independent check with PARI/GP. Run gp -q -f measure.gp.
one(s) = {
  my(x=2^s, j=logint(s-1,2)+3, k=j+2, t=lcm(vector(logint(s,2),i,i)));
  my(last=0, buf=vector(k), seen=0, count=0, rows=matrix(t,4));
  my(w, code, row, outside=0);
  forprime(p=x-2048,2*x,
    if(last, seen++; buf[1+(seen%k)]=(p-last)/2);
    last=p;
    if(p<=x,next);
    if(seen<k,error("insufficient left margin"));
    w=sum(i=0,k-1, 2^i*buf[1+((seen-i)%k)]);
    code=(w\2^j)%4;
    row=1+count%t;
    rows[row,1+code]++;
    count++;
  );
  for(i=1,t, outside+=min(rows[i,1],rows[i,3])+min(rows[i,2],rows[i,4]));
  print(s,",",j,",",t,",",count,",",outside);
}
print("s,j,rank_modulus,prime_endpoints,outside_best_adjacent_pair");
for(s=12,24,one(s));
