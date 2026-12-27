module

public import TruthMines.Results.HeckeTwistDensity.Statement
import TruthMines.Results.HeckeTwistDensity.HalaszDensity

namespace TruthMines.Results.HeckeTwistDensity

public theorem numberFieldHybridLogFreeDensity : Claim.numberFieldHybridLogFreeDensity :=
  numberFieldHybridLogFreeDensity_aux

public theorem degreeTwoRowEnvelope : Claim.degreeTwoRowEnvelope :=
  degreeTwoRowEnvelope_of_density numberFieldHybridLogFreeDensity

end TruthMines.Results.HeckeTwistDensity
