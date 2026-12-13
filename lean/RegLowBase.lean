import WaveRate

/-! The canonical slots differentiated by the observation J. The other
slots are observed only in value, so they need one less derivative. -/
noncomputable section
namespace EMKG.Full.Length

def onlyConfig (y : CanonicalPoint) : CanonicalPoint := ((y.1.1,0),y.2.1,0)

end EMKG.Full.Length
