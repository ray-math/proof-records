import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1009J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 928))
def erdos1011PriceS10A4L5Range1009J0Table : List Erdos1011PriceWitness := [
  ⟨1009, 1, 4, 4, 38⟩,
  ⟨1009, 16, 4, 4, 38⟩,
  ⟨1009, 32, 4, 4, 38⟩,
  ⟨1009, 33, 4, 6, 60⟩,
  ⟨1009, 48, 4, 6, 60⟩,
  ⟨1009, 64, 4, 4, 38⟩,
  ⟨1009, 65, 4, 6, 60⟩,
  ⟨1009, 80, 4, 6, 60⟩,
  ⟨1009, 96, 4, 6, 60⟩,
  ⟨1009, 97, 4, 6, 78⟩,
  ⟨1009, 112, 4, 6, 78⟩,
  ⟨1009, 128, 4, 4, 38⟩,
  ⟨1009, 129, 4, 6, 60⟩,
  ⟨1009, 144, 4, 6, 60⟩,
  ⟨1009, 160, 4, 6, 60⟩,
  ⟨1009, 161, 4, 6, 78⟩,
  ⟨1009, 176, 4, 6, 78⟩,
  ⟨1009, 192, 4, 6, 60⟩,
  ⟨1009, 193, 4, 6, 78⟩,
  ⟨1009, 208, 4, 6, 78⟩,
  ⟨1009, 224, 4, 8, 76⟩,
  ⟨1009, 225, 3, 8, 84⟩,
  ⟨1009, 240, 3, 8, 84⟩,
  ⟨1009, 256, 4, 4, 38⟩,
  ⟨1009, 257, 4, 6, 60⟩,
  ⟨1009, 272, 4, 6, 60⟩,
  ⟨1009, 288, 4, 6, 60⟩,
  ⟨1009, 289, 4, 6, 78⟩,
  ⟨1009, 304, 4, 6, 78⟩,
  ⟨1009, 320, 4, 6, 60⟩,
  ⟨1009, 321, 4, 6, 78⟩,
  ⟨1009, 336, 4, 6, 78⟩,
  ⟨1009, 352, 4, 8, 76⟩,
  ⟨1009, 353, 3, 8, 84⟩,
  ⟨1009, 368, 3, 8, 84⟩,
  ⟨1009, 384, 4, 6, 60⟩,
  ⟨1009, 385, 4, 6, 78⟩,
  ⟨1009, 400, 4, 6, 78⟩,
  ⟨1009, 416, 4, 8, 76⟩,
  ⟨1009, 417, 3, 8, 84⟩,
  ⟨1009, 432, 3, 8, 84⟩,
  ⟨1009, 448, 4, 8, 76⟩,
  ⟨1009, 449, 3, 8, 84⟩,
  ⟨1009, 464, 3, 8, 84⟩,
  ⟨1009, 480, 3, 8, 78⟩,
  ⟨1009, 512, 4, 4, 38⟩,
  ⟨1009, 513, 4, 6, 60⟩,
  ⟨1009, 528, 4, 6, 60⟩,
  ⟨1009, 544, 4, 6, 60⟩,
  ⟨1009, 545, 4, 6, 78⟩,
  ⟨1009, 560, 4, 6, 78⟩,
  ⟨1009, 576, 4, 6, 60⟩,
  ⟨1009, 577, 4, 6, 78⟩,
  ⟨1009, 592, 4, 6, 78⟩,
  ⟨1009, 608, 4, 8, 76⟩,
  ⟨1009, 609, 3, 8, 84⟩,
  ⟨1009, 624, 3, 8, 84⟩,
  ⟨1009, 640, 4, 6, 60⟩,
  ⟨1009, 641, 4, 6, 78⟩,
  ⟨1009, 656, 4, 6, 78⟩,
  ⟨1009, 672, 4, 8, 76⟩,
  ⟨1009, 673, 3, 8, 84⟩,
  ⟨1009, 688, 3, 8, 84⟩,
  ⟨1009, 704, 4, 8, 76⟩,
  ⟨1009, 705, 3, 8, 84⟩,
  ⟨1009, 720, 3, 8, 84⟩,
  ⟨1009, 736, 3, 8, 78⟩,
  ⟨1009, 768, 4, 6, 60⟩,
  ⟨1009, 769, 4, 6, 78⟩,
  ⟨1009, 784, 4, 6, 78⟩,
  ⟨1009, 800, 4, 8, 76⟩,
  ⟨1009, 801, 3, 8, 84⟩,
  ⟨1009, 816, 3, 8, 84⟩,
  ⟨1009, 832, 4, 8, 76⟩,
  ⟨1009, 833, 3, 8, 84⟩,
  ⟨1009, 848, 3, 8, 84⟩,
  ⟨1009, 864, 3, 8, 78⟩,
  ⟨1009, 896, 4, 8, 76⟩,
  ⟨1009, 897, 3, 8, 84⟩,
  ⟨1009, 912, 3, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range1009J0Keys : erdos1011PriceS10A4L5Range1009J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1009J0Domain 1009 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1009J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1009J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1009J0 {R J : Nat}
    (hR : 1009 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 928)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1009J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1009J0Keys erdos1011PriceS10A4L5Range1009J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1009J0
