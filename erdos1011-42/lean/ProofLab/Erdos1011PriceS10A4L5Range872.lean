import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range872Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range872Table : List Erdos1011PriceWitness := [
  ⟨872, 8, 8, 6, 38⟩,
  ⟨872, 32, 8, 8, 40⟩,
  ⟨872, 40, 8, 8, 64⟩,
  ⟨872, 64, 8, 8, 40⟩,
  ⟨872, 72, 8, 8, 64⟩,
  ⟨872, 96, 6, 8, 64⟩,
  ⟨872, 104, 6, 8, 72⟩,
  ⟨872, 256, 8, 8, 40⟩,
  ⟨872, 264, 8, 8, 64⟩,
  ⟨872, 288, 6, 8, 64⟩,
  ⟨872, 296, 6, 8, 72⟩,
  ⟨872, 320, 6, 8, 64⟩,
  ⟨872, 328, 6, 8, 72⟩,
  ⟨872, 352, 6, 8, 66⟩,
  ⟨872, 360, 6, 8, 62⟩,
  ⟨872, 512, 8, 8, 40⟩,
  ⟨872, 520, 8, 8, 64⟩,
  ⟨872, 544, 6, 8, 64⟩,
  ⟨872, 552, 6, 8, 72⟩,
  ⟨872, 576, 6, 8, 64⟩,
  ⟨872, 584, 6, 8, 72⟩,
  ⟨872, 608, 6, 8, 66⟩,
  ⟨872, 616, 6, 8, 62⟩,
  ⟨872, 768, 6, 8, 64⟩,
  ⟨872, 776, 6, 8, 72⟩,
  ⟨872, 800, 6, 8, 66⟩,
  ⟨872, 808, 6, 8, 62⟩,
  ⟨872, 832, 6, 8, 66⟩,
  ⟨872, 840, 6, 8, 62⟩,
  ⟨872, 864, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range872Keys : erdos1011PriceS10A4L5Range872Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range872Domain 872 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range872Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range872Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range872 {R J : Nat}
    (hR : 872 ≤ R ∧ R < 873) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range872Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range872Keys erdos1011PriceS10A4L5Range872Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range872
