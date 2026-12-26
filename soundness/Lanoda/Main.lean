import Lanoda.Levels
import Lanoda.Sound
namespace Lanoda

theorem accepted_sound {allowed n ds E}
    (h : checkAll lanodaLevels allowed n .empty ds = some E) :
    WfEnv (fun c us A => allowed c us A = true) E :=
  checkAll_sound .empty h

end Lanoda
