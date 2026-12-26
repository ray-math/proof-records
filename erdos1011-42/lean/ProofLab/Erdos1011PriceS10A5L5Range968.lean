import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range968Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range968Table : List Erdos1011PriceWitness := [
  ⟨968, 8, 8, 6, 38⟩,
  ⟨968, 64, 8, 8, 40⟩,
  ⟨968, 72, 8, 8, 64⟩,
  ⟨968, 128, 8, 8, 40⟩,
  ⟨968, 136, 8, 8, 64⟩,
  ⟨968, 192, 6, 10, 68⟩,
  ⟨968, 200, 6, 10, 78⟩,
  ⟨968, 256, 8, 8, 40⟩,
  ⟨968, 264, 8, 8, 64⟩,
  ⟨968, 320, 6, 10, 68⟩,
  ⟨968, 328, 6, 10, 78⟩,
  ⟨968, 384, 6, 10, 68⟩,
  ⟨968, 392, 6, 10, 78⟩,
  ⟨968, 448, 6, 10, 72⟩,
  ⟨968, 456, 6, 10, 70⟩,
  ⟨968, 512, 8, 8, 40⟩,
  ⟨968, 520, 8, 8, 64⟩,
  ⟨968, 576, 6, 10, 68⟩,
  ⟨968, 584, 6, 10, 78⟩,
  ⟨968, 640, 6, 10, 68⟩,
  ⟨968, 648, 6, 10, 78⟩,
  ⟨968, 704, 6, 10, 72⟩,
  ⟨968, 712, 6, 10, 70⟩,
  ⟨968, 768, 6, 10, 68⟩,
  ⟨968, 776, 6, 10, 78⟩,
  ⟨968, 832, 6, 10, 72⟩,
  ⟨968, 840, 6, 10, 70⟩,
  ⟨968, 896, 6, 10, 72⟩,
  ⟨968, 904, 6, 10, 70⟩,
  ⟨968, 960, 4, 10, 60⟩,
  ⟨968, 968, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range968Keys : erdos1011PriceS10A5L5Range968Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range968Domain 968 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range968Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range968Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range968 {R J : Nat}
    (hR : 968 ≤ R ∧ R < 969) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range968Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range968Keys erdos1011PriceS10A5L5Range968Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range968
