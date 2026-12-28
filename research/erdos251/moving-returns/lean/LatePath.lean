import LateRoute1
import LateRoute2
import LateRoute3
import LateRoute4
import LateRoute5
import LateRoute6

/-! The complete late path. -/
namespace Parity251

def lateCap : ℕ := 0xd27a8d047ccd76397823db87e575dd76517efd6829d05d5c9ca026dc5561b1765d25781491a061b323e91f6f6a7ed065e1c634a92908e07c998764fa54edc3587eeadf14a679ea1dbeedfd35e9078be63f7a082988ded0403c5553751598b57adf245be44216871cf676085cf2150e8adf98072188bedff21cbaba738540

theorem latePath : Route true 57478 2 65536 lateCap :=
  (LateRoute1.checked)
    |>.join (LateRoute2.checked)
    |>.join (LateRoute3.checked)
    |>.join (LateRoute4.checked)
    |>.join (LateRoute5.checked)
    |>.join (LateRoute6.checked)

end Parity251
#print axioms Parity251.latePath
