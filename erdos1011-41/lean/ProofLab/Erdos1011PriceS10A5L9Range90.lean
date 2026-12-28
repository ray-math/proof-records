import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range90Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range90Table : List Erdos1011PriceWitness := [
  ⟨90, 2, 8, 8, 36⟩,
  ⟨90, 8, 8, 8, 36⟩,
  ⟨90, 10, 8, 10, 54⟩,
  ⟨90, 16, 8, 8, 36⟩,
  ⟨90, 18, 8, 8, 52⟩,
  ⟨90, 64, 8, 8, 36⟩,
  ⟨90, 66, 8, 8, 52⟩,
  ⟨90, 72, 8, 8, 52⟩,
  ⟨90, 74, 8, 10, 56⟩,
  ⟨90, 80, 8, 10, 54⟩,
  ⟨90, 82, 8, 10, 56⟩,
  ⟨91, 1, 8, 8, 42⟩,
  ⟨91, 2, 8, 8, 42⟩,
  ⟨91, 8, 8, 8, 42⟩,
  ⟨91, 9, 6, 8, 66⟩,
  ⟨91, 10, 8, 8, 70⟩,
  ⟨91, 16, 8, 8, 42⟩,
  ⟨91, 17, 6, 8, 66⟩,
  ⟨91, 18, 8, 8, 66⟩,
  ⟨91, 64, 8, 6, 42⟩,
  ⟨91, 65, 6, 8, 66⟩,
  ⟨91, 66, 8, 8, 66⟩,
  ⟨91, 72, 8, 8, 66⟩,
  ⟨91, 73, 6, 8, 72⟩,
  ⟨91, 74, 8, 8, 80⟩,
  ⟨91, 80, 8, 8, 68⟩,
  ⟨91, 81, 6, 10, 74⟩,
  ⟨91, 82, 8, 8, 78⟩,
  ⟨92, 4, 8, 8, 40⟩,
  ⟨92, 8, 8, 10, 36⟩,
  ⟨92, 16, 10, 8, 38⟩,
  ⟨92, 20, 8, 8, 58⟩,
  ⟨92, 64, 10, 6, 38⟩,
  ⟨92, 68, 8, 8, 56⟩,
  ⟨92, 72, 8, 10, 54⟩,
  ⟨92, 80, 8, 8, 58⟩,
  ⟨92, 84, 8, 10, 60⟩,
  ⟨93, 1, 8, 6, 44⟩,
  ⟨93, 4, 8, 8, 44⟩,
  ⟨93, 5, 8, 8, 70⟩,
  ⟨93, 8, 8, 10, 42⟩,
  ⟨93, 9, 6, 10, 66⟩,
  ⟨93, 16, 8, 8, 44⟩,
  ⟨93, 17, 8, 8, 68⟩,
  ⟨93, 20, 8, 8, 68⟩,
  ⟨93, 21, 8, 8, 80⟩,
  ⟨93, 64, 8, 6, 44⟩,
  ⟨93, 65, 8, 6, 68⟩,
  ⟨93, 68, 8, 8, 68⟩,
  ⟨93, 69, 8, 8, 78⟩,
  ⟨93, 72, 6, 10, 66⟩,
  ⟨93, 73, 6, 10, 74⟩,
  ⟨93, 80, 8, 8, 70⟩,
  ⟨93, 81, 8, 8, 78⟩,
  ⟨93, 84, 8, 8, 80⟩,
  ⟨93, 85, 8, 10, 76⟩,
  ⟨94, 2, 8, 8, 44⟩,
  ⟨94, 4, 8, 8, 44⟩,
  ⟨94, 8, 8, 8, 44⟩,
  ⟨94, 10, 8, 10, 70⟩,
  ⟨94, 16, 8, 6, 44⟩,
  ⟨94, 18, 8, 8, 68⟩,
  ⟨94, 20, 8, 8, 70⟩,
  ⟨94, 64, 8, 6, 42⟩,
  ⟨94, 66, 8, 8, 68⟩,
  ⟨94, 68, 8, 8, 68⟩,
  ⟨94, 72, 8, 8, 68⟩,
  ⟨94, 74, 8, 10, 80⟩,
  ⟨94, 80, 8, 8, 68⟩,
  ⟨94, 82, 8, 8, 78⟩,
  ⟨94, 84, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L9Range90Keys : erdos1011PriceS10A5L9Range90Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range90Domain 90 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range90Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range90Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range90 {R J : Nat}
    (hR : 90 ≤ R ∧ R < 95) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range90Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range90Keys erdos1011PriceS10A5L9Range90Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range90
