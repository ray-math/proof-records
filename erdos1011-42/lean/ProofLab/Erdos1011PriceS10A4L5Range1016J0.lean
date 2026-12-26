import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1016J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 928))
def erdos1011PriceS10A4L5Range1016J0Table : List Erdos1011PriceWitness := [
  ⟨1016, 8, 4, 4, 38⟩,
  ⟨1016, 16, 4, 4, 38⟩,
  ⟨1016, 32, 4, 4, 38⟩,
  ⟨1016, 40, 4, 6, 60⟩,
  ⟨1016, 48, 4, 6, 60⟩,
  ⟨1016, 64, 4, 4, 38⟩,
  ⟨1016, 72, 4, 6, 60⟩,
  ⟨1016, 80, 4, 6, 60⟩,
  ⟨1016, 96, 4, 6, 60⟩,
  ⟨1016, 104, 4, 6, 78⟩,
  ⟨1016, 112, 4, 6, 78⟩,
  ⟨1016, 128, 4, 4, 38⟩,
  ⟨1016, 136, 4, 6, 60⟩,
  ⟨1016, 144, 4, 6, 60⟩,
  ⟨1016, 160, 4, 6, 60⟩,
  ⟨1016, 168, 4, 6, 78⟩,
  ⟨1016, 176, 4, 6, 78⟩,
  ⟨1016, 192, 4, 6, 60⟩,
  ⟨1016, 200, 4, 6, 78⟩,
  ⟨1016, 208, 4, 6, 78⟩,
  ⟨1016, 224, 4, 8, 76⟩,
  ⟨1016, 232, 3, 8, 84⟩,
  ⟨1016, 240, 3, 8, 84⟩,
  ⟨1016, 256, 4, 4, 38⟩,
  ⟨1016, 264, 4, 6, 60⟩,
  ⟨1016, 272, 4, 6, 60⟩,
  ⟨1016, 288, 4, 6, 60⟩,
  ⟨1016, 296, 4, 6, 78⟩,
  ⟨1016, 304, 4, 6, 78⟩,
  ⟨1016, 320, 4, 6, 60⟩,
  ⟨1016, 328, 4, 6, 78⟩,
  ⟨1016, 336, 4, 6, 78⟩,
  ⟨1016, 352, 4, 8, 76⟩,
  ⟨1016, 360, 3, 8, 84⟩,
  ⟨1016, 368, 3, 8, 84⟩,
  ⟨1016, 384, 4, 6, 60⟩,
  ⟨1016, 392, 4, 6, 78⟩,
  ⟨1016, 400, 4, 6, 78⟩,
  ⟨1016, 416, 4, 8, 76⟩,
  ⟨1016, 424, 3, 8, 84⟩,
  ⟨1016, 432, 3, 8, 84⟩,
  ⟨1016, 448, 4, 8, 76⟩,
  ⟨1016, 456, 3, 8, 84⟩,
  ⟨1016, 464, 3, 8, 84⟩,
  ⟨1016, 480, 3, 8, 78⟩,
  ⟨1016, 512, 4, 4, 38⟩,
  ⟨1016, 520, 4, 6, 60⟩,
  ⟨1016, 528, 4, 6, 60⟩,
  ⟨1016, 544, 4, 6, 60⟩,
  ⟨1016, 552, 4, 6, 78⟩,
  ⟨1016, 560, 4, 6, 78⟩,
  ⟨1016, 576, 4, 6, 60⟩,
  ⟨1016, 584, 4, 6, 78⟩,
  ⟨1016, 592, 4, 6, 78⟩,
  ⟨1016, 608, 4, 8, 76⟩,
  ⟨1016, 616, 3, 8, 84⟩,
  ⟨1016, 624, 3, 8, 84⟩,
  ⟨1016, 640, 4, 6, 60⟩,
  ⟨1016, 648, 4, 6, 78⟩,
  ⟨1016, 656, 4, 6, 78⟩,
  ⟨1016, 672, 4, 8, 76⟩,
  ⟨1016, 680, 3, 8, 84⟩,
  ⟨1016, 688, 3, 8, 84⟩,
  ⟨1016, 704, 4, 8, 76⟩,
  ⟨1016, 712, 3, 8, 84⟩,
  ⟨1016, 720, 3, 8, 84⟩,
  ⟨1016, 736, 3, 8, 78⟩,
  ⟨1016, 768, 4, 6, 60⟩,
  ⟨1016, 776, 4, 6, 78⟩,
  ⟨1016, 784, 4, 6, 78⟩,
  ⟨1016, 800, 4, 8, 76⟩,
  ⟨1016, 808, 3, 8, 84⟩,
  ⟨1016, 816, 3, 8, 84⟩,
  ⟨1016, 832, 4, 8, 76⟩,
  ⟨1016, 840, 3, 8, 84⟩,
  ⟨1016, 848, 3, 8, 84⟩,
  ⟨1016, 864, 3, 8, 78⟩,
  ⟨1016, 896, 4, 8, 76⟩,
  ⟨1016, 904, 3, 8, 84⟩,
  ⟨1016, 912, 3, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range1016J0Keys : erdos1011PriceS10A4L5Range1016J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1016J0Domain 1016 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1016J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1016J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1016J0 {R J : Nat}
    (hR : 1016 ≤ R ∧ R < 1017) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 928)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1016J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1016J0Keys erdos1011PriceS10A4L5Range1016J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1016J0
