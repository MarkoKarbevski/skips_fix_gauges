import HyperLatent.Basic.Normalization
import HyperLatent.General.Generic
import HyperLatent.General.Families
import HyperLatent.General.Ends
import HyperLatent.General.Free
import HyperLatent.General.Lossless
import HyperLatent.General.Submersion
import HyperLatent.General.Identifiable
import HyperLatent.Latent.Defs
import HyperLatent.Latent.Symmetries
import HyperLatent.Latent.NormalForm
import HyperLatent.Latent.HeadForm
import HyperLatent.Latent.FreeForm
import HyperLatent.Latent.Directions
import HyperLatent.Latent.DirectDefs
import HyperLatent.Latent.Direct
import HyperLatent.Latent.DirectSymmetries
import HyperLatent.Latent.Gains
import HyperLatent.Layers.Spec
import HyperLatent.Layers.FreeForm
import HyperLatent.Layers.FreeSoftmax
import HyperLatent.Layers.HeadForm
import HyperLatent.Layers.Units
import HyperLatent.Layers.Attention
import HyperLatent.Layers.Kinds
import HyperLatent.Layers.Rotary
import HyperLatent.Layers.FreeNumbers
import HyperLatent.Layers.Sees
import HyperLatent.Layers.FreeVariables
import HyperLatent.Layers.Inside
import HyperLatent.Layers.Reduced
import HyperLatent.Streams.Defs
import HyperLatent.Static.Telescope
import HyperLatent.Static.Dense
import HyperLatent.Static.FixedWeights
import HyperLatent.Static.ConnectionDim
import HyperLatent.Static.NormalFormAux
import HyperLatent.Static.NormalForm
import HyperLatent.Sinkhorn.Defs
import HyperLatent.Sinkhorn.Derivative
import HyperLatent.Sinkhorn.TrivialLogits
import HyperLatent.Networks.Families
import HyperLatent.Networks.ChangeOfBasis
import HyperLatent.Networks.DenseLimit
import HyperLatent.Networks.DenseKernel
import HyperLatent.Networks.Dense
import HyperLatent.Networks.Residual
import HyperLatent.Networks.StaticFlat
import HyperLatent.Networks.StaticRank
import HyperLatent.Networks.Static
import HyperLatent.Networks.Identifiable
import HyperLatent.Manifold.Defs
import HyperLatent.Manifold.FirstOrder
import HyperLatent.Manifold.Limit
import HyperLatent.Manifold.Kernel
import HyperLatent.Manifold.Scales
import HyperLatent.Manifold.FunDim
import HyperLatent.Manifold.Reduction
import HyperLatent.Manifold.Identifiable
import HyperLatent.Main
import HyperLatent.GainNetworks
import HyperLatent.Consequences
import HyperLatent.PaperForms
import HyperLatent.GainForms
import HyperLatent.Reductions
import HyperLatent.Comparison
import HyperLatent.Numbers

/-!
# Hyper-connections and latent attention

The definitions and results of the paper in `paper docs/in_progress/mhc_mla_abstract`. Read
`HyperLatent/README.md` first; `HyperLatent/STATEMENTS.md` puts each statement of the paper beside
its name here.
-/
