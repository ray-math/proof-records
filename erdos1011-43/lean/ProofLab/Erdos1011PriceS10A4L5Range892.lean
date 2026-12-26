import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range892Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range892Table : List Erdos1011PriceWitness := [
  ⟨892, 4, 6, 4, 42⟩,
  ⟨892, 8, 6, 6, 42⟩,
  ⟨892, 16, 6, 4, 42⟩,
  ⟨892, 20, 4, 6, 72⟩,
  ⟨892, 32, 6, 6, 42⟩,
  ⟨892, 36, 4, 6, 72⟩,
  ⟨892, 40, 4, 6, 72⟩,
  ⟨892, 48, 4, 6, 72⟩,
  ⟨892, 52, 4, 6, 88⟩,
  ⟨892, 64, 6, 6, 42⟩,
  ⟨892, 68, 4, 6, 72⟩,
  ⟨892, 72, 4, 6, 72⟩,
  ⟨892, 80, 4, 6, 72⟩,
  ⟨892, 84, 4, 6, 88⟩,
  ⟨892, 96, 4, 6, 72⟩,
  ⟨892, 100, 4, 8, 86⟩,
  ⟨892, 104, 4, 8, 84⟩,
  ⟨892, 112, 4, 8, 86⟩,
  ⟨892, 116, 4, 8, 92⟩,
  ⟨892, 256, 6, 6, 42⟩,
  ⟨892, 260, 4, 6, 72⟩,
  ⟨892, 264, 4, 6, 72⟩,
  ⟨892, 272, 4, 6, 72⟩,
  ⟨892, 276, 4, 6, 88⟩,
  ⟨892, 288, 4, 6, 72⟩,
  ⟨892, 292, 4, 8, 86⟩,
  ⟨892, 296, 4, 8, 84⟩,
  ⟨892, 304, 4, 8, 86⟩,
  ⟨892, 308, 4, 8, 92⟩,
  ⟨892, 320, 4, 6, 72⟩,
  ⟨892, 324, 4, 8, 86⟩,
  ⟨892, 328, 4, 8, 84⟩,
  ⟨892, 336, 4, 8, 86⟩,
  ⟨892, 340, 4, 8, 92⟩,
  ⟨892, 352, 4, 8, 84⟩,
  ⟨892, 356, 4, 8, 90⟩,
  ⟨892, 360, 4, 8, 88⟩,
  ⟨892, 368, 4, 8, 90⟩,
  ⟨892, 512, 6, 6, 42⟩,
  ⟨892, 516, 4, 6, 72⟩,
  ⟨892, 520, 4, 6, 72⟩,
  ⟨892, 528, 4, 6, 72⟩,
  ⟨892, 532, 4, 6, 88⟩,
  ⟨892, 544, 4, 6, 72⟩,
  ⟨892, 548, 4, 8, 86⟩,
  ⟨892, 552, 4, 8, 84⟩,
  ⟨892, 560, 4, 8, 86⟩,
  ⟨892, 564, 4, 8, 92⟩,
  ⟨892, 576, 4, 6, 72⟩,
  ⟨892, 580, 4, 8, 86⟩,
  ⟨892, 584, 4, 8, 84⟩,
  ⟨892, 592, 4, 8, 86⟩,
  ⟨892, 596, 4, 8, 92⟩,
  ⟨892, 608, 4, 8, 84⟩,
  ⟨892, 612, 4, 8, 90⟩,
  ⟨892, 616, 4, 8, 88⟩,
  ⟨892, 624, 4, 8, 90⟩,
  ⟨892, 768, 4, 6, 72⟩,
  ⟨892, 772, 4, 8, 86⟩,
  ⟨892, 776, 4, 8, 84⟩,
  ⟨892, 784, 4, 8, 86⟩,
  ⟨892, 788, 4, 8, 92⟩,
  ⟨892, 800, 4, 8, 84⟩,
  ⟨892, 804, 4, 8, 90⟩,
  ⟨892, 808, 4, 8, 88⟩,
  ⟨892, 816, 4, 8, 90⟩,
  ⟨892, 832, 4, 8, 84⟩,
  ⟨892, 836, 4, 8, 90⟩,
  ⟨892, 840, 4, 8, 88⟩,
  ⟨892, 848, 4, 8, 90⟩,
  ⟨892, 864, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L5Range892Keys : erdos1011PriceS10A4L5Range892Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range892Domain 892 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range892Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range892Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range892 {R J : Nat}
    (hR : 892 ≤ R ∧ R < 893) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range892Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range892Keys erdos1011PriceS10A4L5Range892Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range892
