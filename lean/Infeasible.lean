import Transfer
import Propagation

/-! No real tuple can satisfy the numerical necessary conditions of the paper. -/
namespace Erdos644

theorem noRealSolution (x : Vars) : ¬ Constraints (realPoint x) :=
  impossible (realPoint x)

theorem noCounterprofile (p : Profile) : ¬ Requirements p :=
  fun h => impossible (pt p) (transfer p h)

#print axioms noRealSolution
#print axioms noCounterprofile

end Erdos644
