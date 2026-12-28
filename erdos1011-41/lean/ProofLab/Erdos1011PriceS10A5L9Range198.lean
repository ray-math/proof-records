import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range198Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range198Table : List Erdos1011PriceWitness := [
  ⟨198, 2, 8, 8, 36⟩,
  ⟨198, 4, 8, 8, 36⟩,
  ⟨198, 64, 8, 8, 36⟩,
  ⟨198, 66, 8, 10, 54⟩,
  ⟨198, 68, 8, 8, 56⟩,
  ⟨198, 128, 8, 8, 36⟩,
  ⟨198, 130, 8, 10, 52⟩,
  ⟨198, 132, 8, 10, 54⟩,
  ⟨199, 1, 8, 6, 42⟩,
  ⟨199, 2, 8, 8, 42⟩,
  ⟨199, 4, 8, 8, 42⟩,
  ⟨199, 5, 8, 8, 66⟩,
  ⟨199, 64, 8, 8, 42⟩,
  ⟨199, 65, 8, 8, 66⟩,
  ⟨199, 66, 6, 10, 64⟩,
  ⟨199, 68, 8, 8, 68⟩,
  ⟨199, 69, 8, 8, 78⟩,
  ⟨199, 128, 8, 6, 42⟩,
  ⟨199, 129, 8, 8, 68⟩,
  ⟨199, 130, 6, 8, 66⟩,
  ⟨199, 132, 8, 8, 66⟩,
  ⟨199, 133, 8, 8, 80⟩,
  ⟨200, 8, 10, 8, 30⟩,
  ⟨200, 64, 10, 10, 30⟩,
  ⟨200, 72, 8, 10, 40⟩,
  ⟨200, 128, 10, 10, 30⟩,
  ⟨200, 136, 10, 10, 40⟩,
  ⟨201, 1, 8, 8, 38⟩,
  ⟨201, 8, 8, 8, 38⟩,
  ⟨201, 9, 8, 8, 54⟩,
  ⟨201, 64, 8, 10, 36⟩,
  ⟨201, 65, 8, 10, 54⟩,
  ⟨201, 72, 8, 10, 52⟩,
  ⟨201, 73, 8, 10, 54⟩,
  ⟨201, 128, 8, 8, 38⟩,
  ⟨201, 129, 8, 8, 58⟩,
  ⟨201, 136, 8, 8, 56⟩,
  ⟨201, 137, 8, 10, 58⟩,
  ⟨202, 2, 10, 8, 38⟩,
  ⟨202, 8, 10, 8, 38⟩,
  ⟨202, 10, 8, 8, 58⟩,
  ⟨202, 64, 8, 10, 38⟩,
  ⟨202, 66, 8, 10, 56⟩,
  ⟨202, 72, 8, 8, 56⟩,
  ⟨202, 74, 8, 10, 58⟩,
  ⟨202, 128, 8, 10, 38⟩,
  ⟨202, 130, 8, 8, 56⟩,
  ⟨202, 136, 8, 10, 56⟩,
  ⟨202, 138, 8, 10, 58⟩,
  ⟨203, 1, 8, 8, 42⟩,
  ⟨203, 2, 8, 8, 42⟩,
  ⟨203, 8, 8, 6, 42⟩,
  ⟨203, 9, 8, 8, 66⟩,
  ⟨203, 10, 8, 8, 68⟩,
  ⟨203, 64, 8, 8, 42⟩,
  ⟨203, 65, 6, 8, 66⟩,
  ⟨203, 66, 6, 8, 66⟩,
  ⟨203, 72, 6, 8, 66⟩,
  ⟨203, 73, 6, 8, 72⟩,
  ⟨203, 74, 6, 10, 74⟩,
  ⟨203, 128, 8, 8, 42⟩,
  ⟨203, 129, 8, 8, 70⟩,
  ⟨203, 130, 8, 8, 66⟩,
  ⟨203, 136, 8, 8, 66⟩,
  ⟨203, 137, 8, 8, 80⟩,
  ⟨203, 138, 8, 8, 78⟩,
  ⟨204, 4, 8, 8, 36⟩,
  ⟨204, 8, 8, 8, 36⟩,
  ⟨204, 64, 8, 8, 36⟩,
  ⟨204, 68, 8, 10, 54⟩,
  ⟨204, 72, 8, 10, 52⟩,
  ⟨204, 128, 8, 8, 36⟩,
  ⟨204, 132, 8, 8, 56⟩,
  ⟨204, 136, 8, 10, 54⟩]

theorem erdos1011PriceS10A5L9Range198Keys : erdos1011PriceS10A5L9Range198Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range198Domain 198 7 := by decide +kernel

theorem erdos1011PriceS10A5L9Range198Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range198Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range198 {R J : Nat}
    (hR : 198 ≤ R ∧ R < 205) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range198Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range198Keys erdos1011PriceS10A5L9Range198Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range198
