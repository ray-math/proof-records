import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range91Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range91Table : List Erdos1011PriceWitness := [
  ⟨91, 1, 10, 10, 50⟩,
  ⟨91, 2, 10, 8, 50⟩,
  ⟨91, 8, 10, 8, 50⟩,
  ⟨91, 9, 10, 10, 80⟩,
  ⟨91, 10, 10, 10, 80⟩,
  ⟨91, 16, 10, 10, 50⟩,
  ⟨91, 18, 10, 10, 80⟩,
  ⟨91, 64, 10, 10, 50⟩,
  ⟨91, 65, 10, 10, 80⟩,
  ⟨91, 66, 10, 10, 80⟩,
  ⟨91, 72, 10, 10, 80⟩,
  ⟨91, 73, 8, 10, 90⟩,
  ⟨91, 74, 10, 10, 90⟩,
  ⟨91, 80, 10, 10, 80⟩,
  ⟨91, 82, 8, 10, 90⟩,
  ⟨92, 4, 10, 10, 40⟩,
  ⟨92, 8, 10, 10, 40⟩,
  ⟨92, 16, 10, 10, 40⟩,
  ⟨92, 20, 10, 10, 60⟩,
  ⟨92, 64, 10, 10, 40⟩,
  ⟨92, 68, 10, 10, 60⟩,
  ⟨92, 72, 10, 10, 60⟩,
  ⟨92, 80, 10, 10, 60⟩,
  ⟨92, 84, 10, 10, 60⟩,
  ⟨93, 1, 10, 8, 50⟩,
  ⟨93, 4, 10, 8, 50⟩,
  ⟨93, 5, 10, 10, 80⟩,
  ⟨93, 8, 10, 10, 50⟩,
  ⟨93, 9, 10, 10, 80⟩,
  ⟨93, 16, 10, 10, 50⟩,
  ⟨93, 20, 10, 10, 80⟩,
  ⟨93, 64, 10, 10, 50⟩,
  ⟨93, 65, 10, 10, 80⟩,
  ⟨93, 68, 10, 10, 80⟩,
  ⟨93, 69, 10, 10, 90⟩,
  ⟨93, 72, 10, 10, 80⟩,
  ⟨93, 73, 8, 10, 90⟩,
  ⟨93, 80, 10, 10, 80⟩,
  ⟨93, 84, 8, 10, 90⟩,
  ⟨94, 2, 10, 8, 50⟩,
  ⟨94, 4, 10, 10, 50⟩,
  ⟨94, 8, 10, 10, 50⟩,
  ⟨94, 10, 10, 10, 80⟩,
  ⟨94, 16, 10, 8, 50⟩,
  ⟨94, 18, 10, 10, 80⟩,
  ⟨94, 20, 10, 10, 80⟩,
  ⟨94, 64, 10, 10, 50⟩,
  ⟨94, 66, 10, 10, 80⟩,
  ⟨94, 68, 10, 10, 80⟩,
  ⟨94, 72, 10, 10, 80⟩,
  ⟨94, 74, 8, 10, 90⟩,
  ⟨94, 80, 10, 10, 80⟩,
  ⟨94, 82, 10, 10, 90⟩,
  ⟨94, 84, 8, 10, 90⟩,
  ⟨95, 1, 8, 8, 60⟩,
  ⟨95, 2, 8, 8, 60⟩,
  ⟨95, 4, 8, 8, 60⟩,
  ⟨95, 5, 8, 10, 92⟩,
  ⟨95, 8, 8, 8, 60⟩,
  ⟨95, 9, 8, 10, 92⟩,
  ⟨95, 10, 8, 10, 92⟩,
  ⟨95, 16, 8, 8, 60⟩,
  ⟨95, 18, 8, 10, 92⟩,
  ⟨95, 20, 8, 10, 92⟩,
  ⟨95, 64, 8, 8, 60⟩,
  ⟨95, 65, 8, 10, 92⟩,
  ⟨95, 66, 8, 10, 92⟩,
  ⟨95, 68, 8, 10, 92⟩,
  ⟨95, 69, 8, 10, 108⟩,
  ⟨95, 72, 8, 10, 92⟩,
  ⟨95, 73, 8, 10, 108⟩,
  ⟨95, 74, 8, 10, 108⟩,
  ⟨95, 80, 8, 10, 92⟩,
  ⟨95, 82, 8, 10, 108⟩,
  ⟨95, 84, 8, 10, 108⟩,
  ⟨96, 32, 10, 10, 20⟩,
  ⟨96, 64, 10, 10, 20⟩,
  ⟨96, 96, 0, 10, 20⟩]

theorem erdos1011PriceS10A5L5Range91Keys : erdos1011PriceS10A5L5Range91Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range91Domain 91 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range91Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range91Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range91 {R J : Nat}
    (hR : 91 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range91Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range91Keys erdos1011PriceS10A5L5Range91Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range91
