import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range90Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range90Table : List Erdos1011PriceWitness := [
  ⟨90, 2, 6, 6, 28⟩,
  ⟨90, 8, 6, 6, 28⟩,
  ⟨90, 10, 6, 8, 42⟩,
  ⟨90, 16, 6, 6, 28⟩,
  ⟨90, 18, 6, 6, 40⟩,
  ⟨90, 64, 6, 6, 28⟩,
  ⟨90, 66, 6, 6, 40⟩,
  ⟨90, 72, 6, 6, 40⟩,
  ⟨90, 74, 6, 8, 44⟩,
  ⟨90, 80, 6, 8, 42⟩,
  ⟨90, 82, 6, 8, 44⟩,
  ⟨91, 1, 6, 6, 32⟩,
  ⟨91, 2, 6, 6, 32⟩,
  ⟨91, 8, 6, 6, 32⟩,
  ⟨91, 9, 4, 6, 50⟩,
  ⟨91, 10, 6, 6, 54⟩,
  ⟨91, 16, 6, 6, 32⟩,
  ⟨91, 17, 4, 6, 50⟩,
  ⟨91, 18, 6, 6, 50⟩,
  ⟨91, 64, 6, 4, 32⟩,
  ⟨91, 65, 4, 6, 50⟩,
  ⟨91, 66, 6, 6, 50⟩,
  ⟨91, 72, 6, 6, 50⟩,
  ⟨91, 73, 4, 6, 54⟩,
  ⟨91, 74, 4, 6, 62⟩,
  ⟨91, 80, 6, 6, 52⟩,
  ⟨91, 81, 4, 8, 56⟩,
  ⟨91, 82, 4, 6, 60⟩,
  ⟨92, 4, 6, 6, 32⟩,
  ⟨92, 8, 6, 8, 28⟩,
  ⟨92, 16, 8, 6, 30⟩,
  ⟨92, 20, 6, 6, 46⟩,
  ⟨92, 64, 8, 4, 30⟩,
  ⟨92, 68, 6, 6, 44⟩,
  ⟨92, 72, 6, 8, 42⟩,
  ⟨92, 80, 6, 6, 46⟩,
  ⟨92, 84, 6, 8, 48⟩,
  ⟨93, 1, 6, 4, 34⟩,
  ⟨93, 4, 6, 6, 34⟩,
  ⟨93, 5, 6, 6, 54⟩,
  ⟨93, 8, 6, 8, 32⟩,
  ⟨93, 9, 4, 8, 50⟩,
  ⟨93, 16, 6, 6, 34⟩,
  ⟨93, 17, 6, 6, 52⟩,
  ⟨93, 20, 6, 6, 52⟩,
  ⟨93, 21, 6, 6, 62⟩,
  ⟨93, 64, 6, 4, 34⟩,
  ⟨93, 65, 6, 4, 52⟩,
  ⟨93, 68, 6, 6, 52⟩,
  ⟨93, 69, 6, 6, 60⟩,
  ⟨93, 72, 4, 8, 50⟩,
  ⟨93, 73, 4, 8, 56⟩,
  ⟨93, 80, 6, 6, 54⟩,
  ⟨93, 81, 6, 6, 60⟩,
  ⟨93, 84, 6, 6, 62⟩,
  ⟨93, 85, 6, 8, 60⟩,
  ⟨94, 2, 6, 6, 34⟩,
  ⟨94, 4, 6, 6, 34⟩,
  ⟨94, 8, 6, 6, 34⟩,
  ⟨94, 10, 4, 8, 54⟩,
  ⟨94, 16, 6, 4, 34⟩,
  ⟨94, 18, 6, 6, 52⟩,
  ⟨94, 20, 6, 6, 54⟩,
  ⟨94, 64, 6, 4, 32⟩,
  ⟨94, 66, 6, 6, 52⟩,
  ⟨94, 68, 6, 6, 52⟩,
  ⟨94, 72, 6, 6, 52⟩,
  ⟨94, 74, 4, 8, 62⟩,
  ⟨94, 80, 6, 6, 52⟩,
  ⟨94, 82, 6, 6, 60⟩,
  ⟨94, 84, 6, 8, 62⟩]

theorem erdos1011PriceS9A4L9Range90Keys : erdos1011PriceS9A4L9Range90Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range90Domain 90 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range90Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range90Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range90 {R J : Nat}
    (hR : 90 ≤ R ∧ R < 95) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range90Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range90Keys erdos1011PriceS9A4L9Range90Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range90
