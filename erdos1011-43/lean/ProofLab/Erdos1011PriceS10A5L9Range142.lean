import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range142Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range142Table : List Erdos1011PriceWitness := [
  ⟨142, 2, 8, 8, 38⟩,
  ⟨142, 4, 8, 10, 36⟩,
  ⟨142, 8, 8, 8, 38⟩,
  ⟨142, 10, 8, 10, 56⟩,
  ⟨142, 128, 8, 8, 38⟩,
  ⟨142, 130, 8, 8, 54⟩,
  ⟨142, 132, 8, 10, 54⟩,
  ⟨142, 136, 8, 8, 56⟩,
  ⟨142, 138, 8, 10, 58⟩,
  ⟨143, 1, 8, 6, 44⟩,
  ⟨143, 2, 8, 8, 44⟩,
  ⟨143, 4, 8, 8, 44⟩,
  ⟨143, 5, 8, 8, 70⟩,
  ⟨143, 8, 8, 8, 44⟩,
  ⟨143, 9, 8, 8, 68⟩,
  ⟨143, 10, 8, 10, 70⟩,
  ⟨143, 128, 8, 6, 42⟩,
  ⟨143, 129, 8, 8, 68⟩,
  ⟨143, 130, 8, 8, 68⟩,
  ⟨143, 132, 8, 8, 68⟩,
  ⟨143, 133, 8, 10, 80⟩,
  ⟨143, 136, 8, 8, 68⟩,
  ⟨143, 137, 8, 8, 78⟩,
  ⟨143, 138, 8, 10, 80⟩,
  ⟨144, 16, 10, 10, 20⟩,
  ⟨144, 128, 10, 10, 20⟩,
  ⟨144, 144, 0, 10, 20⟩,
  ⟨145, 1, 10, 8, 28⟩,
  ⟨145, 16, 8, 10, 28⟩,
  ⟨145, 17, 8, 10, 38⟩,
  ⟨145, 128, 8, 8, 30⟩,
  ⟨145, 129, 8, 10, 40⟩,
  ⟨145, 144, 8, 10, 36⟩,
  ⟨145, 145, 0, 10, 30⟩,
  ⟨146, 2, 10, 10, 30⟩,
  ⟨146, 16, 10, 10, 30⟩,
  ⟨146, 18, 8, 10, 40⟩,
  ⟨146, 128, 10, 10, 30⟩,
  ⟨146, 130, 8, 10, 40⟩,
  ⟨146, 144, 8, 10, 40⟩,
  ⟨146, 146, 0, 10, 30⟩,
  ⟨147, 1, 8, 8, 38⟩,
  ⟨147, 2, 8, 10, 36⟩,
  ⟨147, 16, 8, 8, 38⟩,
  ⟨147, 17, 8, 8, 56⟩,
  ⟨147, 18, 8, 10, 52⟩,
  ⟨147, 128, 8, 8, 38⟩,
  ⟨147, 129, 8, 8, 58⟩,
  ⟨147, 130, 8, 10, 54⟩,
  ⟨147, 144, 8, 8, 54⟩,
  ⟨147, 145, 8, 10, 58⟩,
  ⟨147, 146, 8, 10, 54⟩,
  ⟨148, 4, 10, 8, 28⟩,
  ⟨148, 16, 8, 8, 30⟩,
  ⟨148, 20, 8, 10, 40⟩,
  ⟨148, 128, 8, 10, 28⟩,
  ⟨148, 132, 8, 10, 38⟩,
  ⟨148, 144, 8, 10, 36⟩,
  ⟨148, 148, 0, 10, 30⟩,
  ⟨149, 1, 8, 8, 36⟩,
  ⟨149, 4, 8, 8, 36⟩,
  ⟨149, 5, 8, 8, 52⟩,
  ⟨149, 16, 8, 8, 36⟩,
  ⟨149, 17, 8, 8, 52⟩,
  ⟨149, 20, 8, 8, 54⟩,
  ⟨149, 21, 8, 8, 56⟩,
  ⟨149, 128, 8, 8, 36⟩,
  ⟨149, 129, 8, 8, 54⟩,
  ⟨149, 132, 8, 8, 52⟩,
  ⟨149, 133, 8, 8, 56⟩,
  ⟨149, 144, 6, 8, 52⟩,
  ⟨149, 145, 6, 8, 52⟩,
  ⟨149, 148, 6, 8, 52⟩,
  ⟨149, 149, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range142Keys : erdos1011PriceS10A5L9Range142Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range142Domain 142 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range142Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range142Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range142 {R J : Nat}
    (hR : 142 ≤ R ∧ R < 150) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range142Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range142Keys erdos1011PriceS10A5L9Range142Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range142
