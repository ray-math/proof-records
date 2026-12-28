import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range936Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range936Table : List Erdos1011PriceWitness := [
  ⟨936, 8, 8, 6, 38⟩,
  ⟨936, 32, 8, 8, 40⟩,
  ⟨936, 40, 8, 8, 64⟩,
  ⟨936, 128, 8, 8, 40⟩,
  ⟨936, 136, 8, 8, 64⟩,
  ⟨936, 160, 6, 8, 64⟩,
  ⟨936, 168, 6, 8, 72⟩,
  ⟨936, 256, 8, 8, 40⟩,
  ⟨936, 264, 8, 8, 64⟩,
  ⟨936, 288, 6, 8, 64⟩,
  ⟨936, 296, 6, 8, 72⟩,
  ⟨936, 384, 6, 8, 64⟩,
  ⟨936, 392, 6, 8, 72⟩,
  ⟨936, 416, 6, 8, 66⟩,
  ⟨936, 424, 6, 8, 62⟩,
  ⟨936, 512, 8, 8, 40⟩,
  ⟨936, 520, 8, 8, 64⟩,
  ⟨936, 544, 6, 8, 64⟩,
  ⟨936, 552, 6, 8, 72⟩,
  ⟨936, 640, 6, 8, 64⟩,
  ⟨936, 648, 6, 8, 72⟩,
  ⟨936, 672, 6, 8, 66⟩,
  ⟨936, 680, 6, 8, 62⟩,
  ⟨936, 768, 6, 8, 64⟩,
  ⟨936, 776, 6, 8, 72⟩,
  ⟨936, 800, 6, 8, 66⟩,
  ⟨936, 808, 6, 8, 62⟩,
  ⟨936, 896, 6, 8, 66⟩,
  ⟨936, 904, 6, 8, 62⟩,
  ⟨936, 928, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range936Keys : erdos1011PriceS10A4L5Range936Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range936Domain 936 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range936Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range936Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range936 {R J : Nat}
    (hR : 936 ≤ R ∧ R < 937) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range936Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range936Keys erdos1011PriceS10A4L5Range936Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range936
