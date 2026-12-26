import Diffusion.Basis.LayerNorm
import Diffusion.Basis.TwoTimesteps
import Diffusion.Design.FiveCoordinates
import Diffusion.Design.Ops
import Diffusion.Design.Qwen21Reduction
import Diffusion.Design.QwenImage
import Diffusion.Design.QwenImage21
import Diffusion.Design.QwenImageReduction
import Diffusion.Design.Scores
import Diffusion.Design.Sizes
import Diffusion.Design.Wan
import Diffusion.Design.WanReduction
import Diffusion.Exact.Ends
import Diffusion.Exact.LaterLayers
import Diffusion.Exact.OneTimestep
import Diffusion.Exact.Text
import Diffusion.Exact.Timesteps
import Diffusion.General.FunDim
import Diffusion.General.Generic
import Diffusion.Main
import Diffusion.Modulated.Compare
import Diffusion.Modulated.Computed
import Diffusion.Modulated.Defs
import Diffusion.Modulated.Fold
import Diffusion.Modulated.Generic
import Diffusion.Modulated.Kinds
import Diffusion.Modulated.Layers
import Diffusion.Modulated.Theorem
import Diffusion.Modulated.Transformer
import Diffusion.Pathway.Defs
import Diffusion.Pathway.Generic
import Diffusion.Pathway.Special
import Diffusion.Pathway.Theorem
import Diffusion.Pathway.Timesteps

/-!
# Diffusion transformers

The definitions and results of the paper in `paper docs/in_progress/diffusion_abstract`. Read
`Diffusion/README.md` first.
-/
