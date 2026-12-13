import TruthMines.Core.DegreeDiameterCertificate
import TruthMines.DegreeDiameterBounds.PureKernelCert

set_option autoImplicit false

/-!
# Degree-Diameter Simple-Graph Certificate Soundness Re-Exports

Re-exports the general `SimpleGraph` degree-diameter definitions and pure-kernel slice soundness
theorems from `TruthMines.Core.DegreeDiameterCertificate` for `TruthMines.DegreeDiameterBounds`.
-/

namespace TruthMines.DegreeDiameterBounds

export TruthMines.DegreeDiameter (
  IsDegreeDiameterGraph DegreeDiameterLowerBound DegreeDiameterUpperBound
  verifyAdjSliceFast_combine verifyDiamMulSliceWithWeightsFast_combine
  degreeDiameterLowerBound_of_oneSlice
  degreeDiameterLowerBound_of_twoSlices_withWeights
  degreeDiameterLowerBound_of_twoSlices_anyDiam
  degreeDiameterLowerBound_of_twoSlices
)

end TruthMines.DegreeDiameterBounds
