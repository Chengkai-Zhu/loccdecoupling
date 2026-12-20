import Decoupling.Achievability.FiniteRate

namespace Decoupling.Achievability

example : 0 < decoderRate (1 / 3) := decoderRate_pos (by norm_num)

#print axioms decoderRate_pos
#print axioms finite_error_rate
#print axioms finiteDecoder_reference_rate

end Decoupling.Achievability
