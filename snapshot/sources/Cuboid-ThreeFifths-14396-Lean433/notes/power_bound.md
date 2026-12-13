# 规范化边的整段素数幂界（已通过 Lean 检查）

令 a 为正整数边，偶边取 N=a/2，奇边取 N=a。设 N=q m，q=p^k，p 为素数，若 p 不同时整除另外两条边，目标证明 q≤n，其中 n=m²。无需预设 p 不整除 m。设 Q=q²，反设 q>n，故 Q≥n²+2n+1。

将另两边从小到大排列，连同它们的面对角线乘 2（若 a 偶则不乘 2），得到 x≤y<z，x²+y²=z²。对每个 v=x,y,z 有 h_v²=v²+4Qn（奇边取对应对角线乘 2，偶边直接取对应对角线），于是 d_v=(h_v−v)/2, e_v=(h_v+v)/2 都为正整数，且
d_ve_v=Qn，e_v−d_v=v，d_x≥d_y>d_z，e_x≤e_y<e_z。
p 不整除 x,y 中的至少一个（奇边时 p≠2），所以三者中至少两个是模 p 单位。凡是单位 v，p 不能同时整除两因子，Q 必整除其一；d_v²<Qn<Q²，故 Q|e_v，且 d_v|n、p∤d_v。若 x 不是单位，则 y,z 都是单位，e_z−e_y≥Q，故 x≥z−y≥Q，从而 d_x≤n。若 x 是单位同样有 d_x≤n。因此所有 d_v≤n<q。由 p^(2k)|d_ve_v、d_v<q 得 q|e_v。

展开 x²+y²=z² 得
d_x²+d_y²+e_x²+e_y²=d_z²+e_z²+2Qn。
模 Q 下 d_x²+d_y²−d_z² 是 Q 的倍数，且为正、小于 2Q，故
(1) d_x²+d_y²=d_z²+Q；
(2) e_x²+e_y²=e_z²+Q(2n−1)。
若 x 不是单位，e_y,e_z 均为正的 Q 倍数，e_z²−e_y²≥3Q²，故 e_x²≥3Q²；但 (1) 给出 2d_x²≥Q，故 d_x²e_x²≥Q³>Q²n²，矛盾。因此 x 是单位，d_x|n。由 2d_x²≥Q>n² 得 d_x=n，故 e_x=Q。特别地 d_y²≥Q−n²>2n。

记 L=2n−1。至少有 y 或 z 是单位。
若 y 是单位，e_y=Qt，d_yt=n，H=1+t²。由 (2) 得 e_z²+QL=Q²H。乘 d_z² 并代入 d_z²e_z²=Q²n²，故 Q|Ld_z²。由 (1) 得 Q|L(d_x²+d_y²)=Ld_y²H，p∤d_y，消去 d_y² 得 Q|LH。又 d_y²t²=n²、d_y²>2n 得 2t²<n，故 2H≤n+2。
若 z 是单位，e_z=Qt，d_zt=n，H=t²−1>0。由 (2) 得 e_y²=Q²H+QL。乘 d_y² 得 Q|Ld_y²；利用 (1) 得 Q|L(d_x²−d_z²)=Ld_z²H，消去 d_z² 得 Q|LH。同式还给出 d_y²H≤n²，由 d_y²>2n 得 2H<n。
两种情况均有 0<LH≤(2n−1)(n+2)/2<Q，矛盾。

重点查错：q 为整段素数幂而非素数，不能从 q∤d_v 直接跳到 Q|e_v；仅当 v 是单位时有 Q|e_v。非单位必须先用大小关系推出 d_v<q，进而仅用 q|e_v。这是上述思路与仅做模 p² 的区别。

Lean 对应：Facts.lean（因子化）→Orient.lean（单位与有序性）→Residue.lean（式 1、2 和最小因子）→Obstruction.lean（两种情形）→EdgeBound.lean（恢复公开题面）→Consequences.lean（推论）。
