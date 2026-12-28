import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range968Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range968Table : List Erdos1011PriceWitness := [
  ⟨968, 8, 8, 6, 38⟩,
  ⟨968, 64, 8, 8, 40⟩,
  ⟨968, 72, 8, 8, 64⟩,
  ⟨968, 128, 8, 8, 40⟩,
  ⟨968, 136, 8, 8, 64⟩,
  ⟨968, 192, 6, 8, 64⟩,
  ⟨968, 200, 6, 8, 72⟩,
  ⟨968, 256, 8, 8, 40⟩,
  ⟨968, 264, 8, 8, 64⟩,
  ⟨968, 320, 6, 8, 64⟩,
  ⟨968, 328, 6, 8, 72⟩,
  ⟨968, 384, 6, 8, 64⟩,
  ⟨968, 392, 6, 8, 72⟩,
  ⟨968, 448, 6, 8, 66⟩,
  ⟨968, 456, 6, 8, 62⟩,
  ⟨968, 512, 8, 8, 40⟩,
  ⟨968, 520, 8, 8, 64⟩,
  ⟨968, 576, 6, 8, 64⟩,
  ⟨968, 584, 6, 8, 72⟩,
  ⟨968, 640, 6, 8, 64⟩,
  ⟨968, 648, 6, 8, 72⟩,
  ⟨968, 704, 6, 8, 66⟩,
  ⟨968, 712, 6, 8, 62⟩,
  ⟨968, 768, 6, 8, 64⟩,
  ⟨968, 776, 6, 8, 72⟩,
  ⟨968, 832, 6, 8, 66⟩,
  ⟨968, 840, 6, 8, 62⟩,
  ⟨968, 896, 6, 8, 66⟩,
  ⟨968, 904, 6, 8, 62⟩,
  ⟨968, 960, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range968Keys : erdos1011PriceS10A4L5Range968Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range968Domain 968 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range968Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range968Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range968 {R J : Nat}
    (hR : 968 ≤ R ∧ R < 969) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range968Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range968Keys erdos1011PriceS10A4L5Range968Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range968
