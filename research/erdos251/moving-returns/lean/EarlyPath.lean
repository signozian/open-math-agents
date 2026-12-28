import EarlyRoute1
import EarlyRoute2
import EarlyRoute3
import EarlyRoute4
import EarlyRoute5
import EarlyRoute6
import EarlyRoute7
import EarlyRoute8
import EarlyRoute9
import EarlyRoute10
import EarlyRoute11

/-! The complete early path. -/
namespace Parity251

def earlyCap : ℕ := 0x195df9f05d4b7f6330ec1990f2afe610dcecc5a5efc744c307665fb83c865624e497860e3b7360d58560c66352703c6b7b8ee74b0101493c75a2b3762918ed46910dbb840db7f0dc0d47b4e7ab109bddb9fe98c7a1c5fe116ec2bbb1e4d4599acf6f2c86747c18f09d81d24f4c8c7ae2b3ae690f543f2ca9a837ffd095c6424abc6e3e34297ae8e5433974f1bcb5b09b14695990194d4435ff2aca52db0ce77705c19ae91d90149c7990ed1f0623bed00e2d1fbd4cfb1c047e86ed4578334f36e32e7cfd9c223234cd6e74a8d2d9ff3a3d0741858d24a2c95c369e470cea76a42048402a76949ef194fab1f21920090031c59492749f51890c25a85d35d8a44bc

theorem earlyPath : Route false 34674 2 51011 earlyCap :=
  (EarlyRoute1.checked)
    |>.join (EarlyRoute2.checked)
    |>.join (EarlyRoute3.checked)
    |>.join (EarlyRoute4.checked)
    |>.join (EarlyRoute5.checked)
    |>.join (EarlyRoute6.checked)
    |>.join (EarlyRoute7.checked)
    |>.join (EarlyRoute8.checked)
    |>.join (EarlyRoute9.checked)
    |>.join (EarlyRoute10.checked)
    |>.join (EarlyRoute11.checked)

end Parity251
#print axioms Parity251.earlyPath
