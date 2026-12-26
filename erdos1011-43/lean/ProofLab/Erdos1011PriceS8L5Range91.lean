import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range91Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range91Table : List Erdos1011PriceWitness := [
  ⟨91, 1, 6, 6, 36⟩,
  ⟨91, 2, 6, 4, 36⟩,
  ⟨91, 8, 6, 4, 36⟩,
  ⟨91, 9, 6, 6, 56⟩,
  ⟨91, 10, 6, 6, 56⟩,
  ⟨91, 16, 6, 6, 36⟩,
  ⟨91, 18, 6, 6, 56⟩,
  ⟨91, 64, 6, 6, 36⟩,
  ⟨91, 65, 4, 8, 56⟩,
  ⟨91, 66, 6, 6, 56⟩,
  ⟨91, 72, 6, 6, 56⟩,
  ⟨91, 73, 4, 8, 64⟩,
  ⟨91, 74, 6, 8, 66⟩,
  ⟨91, 80, 4, 8, 56⟩,
  ⟨91, 82, 4, 8, 64⟩,
  ⟨92, 4, 8, 6, 32⟩,
  ⟨92, 8, 8, 8, 32⟩,
  ⟨92, 16, 8, 6, 32⟩,
  ⟨92, 20, 6, 8, 48⟩,
  ⟨92, 64, 8, 8, 32⟩,
  ⟨92, 68, 6, 8, 48⟩,
  ⟨92, 72, 6, 8, 48⟩,
  ⟨92, 80, 6, 8, 48⟩,
  ⟨92, 84, 6, 8, 52⟩,
  ⟨93, 1, 6, 4, 36⟩,
  ⟨93, 4, 6, 4, 36⟩,
  ⟨93, 5, 6, 6, 56⟩,
  ⟨93, 8, 6, 6, 36⟩,
  ⟨93, 9, 6, 6, 56⟩,
  ⟨93, 16, 6, 6, 36⟩,
  ⟨93, 20, 6, 6, 56⟩,
  ⟨93, 64, 6, 6, 36⟩,
  ⟨93, 65, 6, 6, 56⟩,
  ⟨93, 68, 6, 6, 56⟩,
  ⟨93, 69, 6, 8, 66⟩,
  ⟨93, 72, 4, 8, 56⟩,
  ⟨93, 73, 4, 8, 64⟩,
  ⟨93, 80, 4, 8, 56⟩,
  ⟨93, 84, 4, 8, 64⟩,
  ⟨94, 2, 6, 4, 36⟩,
  ⟨94, 4, 6, 6, 36⟩,
  ⟨94, 8, 6, 6, 36⟩,
  ⟨94, 10, 6, 6, 56⟩,
  ⟨94, 16, 6, 4, 36⟩,
  ⟨94, 18, 6, 6, 56⟩,
  ⟨94, 20, 6, 6, 56⟩,
  ⟨94, 64, 6, 6, 36⟩,
  ⟨94, 66, 6, 6, 56⟩,
  ⟨94, 68, 4, 8, 56⟩,
  ⟨94, 72, 4, 8, 56⟩,
  ⟨94, 74, 4, 8, 64⟩,
  ⟨94, 80, 6, 6, 56⟩,
  ⟨94, 82, 6, 8, 66⟩,
  ⟨94, 84, 4, 8, 64⟩,
  ⟨95, 1, 4, 4, 36⟩,
  ⟨95, 2, 4, 4, 36⟩,
  ⟨95, 4, 4, 4, 36⟩,
  ⟨95, 5, 4, 6, 54⟩,
  ⟨95, 8, 4, 4, 36⟩,
  ⟨95, 9, 4, 6, 54⟩,
  ⟨95, 10, 4, 6, 54⟩,
  ⟨95, 16, 4, 4, 36⟩,
  ⟨95, 18, 4, 6, 54⟩,
  ⟨95, 20, 4, 6, 54⟩,
  ⟨95, 64, 4, 4, 36⟩,
  ⟨95, 65, 4, 6, 54⟩,
  ⟨95, 66, 4, 6, 54⟩,
  ⟨95, 68, 4, 6, 54⟩,
  ⟨95, 69, 4, 8, 68⟩,
  ⟨95, 72, 4, 6, 54⟩,
  ⟨95, 73, 4, 8, 68⟩,
  ⟨95, 74, 4, 8, 68⟩,
  ⟨95, 80, 4, 6, 54⟩,
  ⟨95, 82, 4, 8, 68⟩,
  ⟨95, 84, 4, 8, 68⟩,
  ⟨96, 32, 8, 8, 16⟩,
  ⟨96, 64, 8, 8, 16⟩,
  ⟨96, 96, 0, 10, 20⟩]

theorem erdos1011PriceS8L5Range91Keys : erdos1011PriceS8L5Range91Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range91Domain 91 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range91Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range91Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range91 {R J : Nat}
    (hR : 91 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range91Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range91Keys erdos1011PriceS8L5Range91Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range91
