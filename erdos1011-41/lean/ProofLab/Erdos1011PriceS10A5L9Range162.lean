import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range162Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range162Table : List Erdos1011PriceWitness := [
  ⟨162, 2, 8, 10, 28⟩,
  ⟨162, 32, 10, 8, 28⟩,
  ⟨162, 34, 8, 10, 38⟩,
  ⟨162, 128, 8, 8, 30⟩,
  ⟨162, 130, 8, 10, 36⟩,
  ⟨162, 160, 8, 10, 40⟩,
  ⟨162, 162, 0, 10, 30⟩,
  ⟨163, 1, 8, 8, 38⟩,
  ⟨163, 2, 8, 10, 36⟩,
  ⟨163, 32, 8, 8, 38⟩,
  ⟨163, 33, 8, 8, 54⟩,
  ⟨163, 34, 8, 10, 54⟩,
  ⟨163, 128, 8, 6, 38⟩,
  ⟨163, 129, 8, 8, 56⟩,
  ⟨163, 130, 8, 8, 54⟩,
  ⟨163, 160, 8, 8, 54⟩,
  ⟨163, 161, 8, 10, 58⟩,
  ⟨163, 162, 8, 10, 56⟩,
  ⟨164, 4, 8, 10, 28⟩,
  ⟨164, 32, 8, 8, 30⟩,
  ⟨164, 36, 8, 10, 36⟩,
  ⟨164, 128, 10, 8, 28⟩,
  ⟨164, 132, 8, 10, 38⟩,
  ⟨164, 160, 8, 10, 40⟩,
  ⟨164, 164, 0, 10, 30⟩,
  ⟨165, 1, 8, 8, 36⟩,
  ⟨165, 4, 8, 8, 36⟩,
  ⟨165, 5, 8, 8, 54⟩,
  ⟨165, 32, 8, 8, 36⟩,
  ⟨165, 33, 8, 8, 52⟩,
  ⟨165, 36, 6, 8, 52⟩,
  ⟨165, 37, 6, 8, 52⟩,
  ⟨165, 128, 8, 8, 36⟩,
  ⟨165, 129, 8, 8, 52⟩,
  ⟨165, 132, 8, 8, 52⟩,
  ⟨165, 133, 8, 8, 56⟩,
  ⟨165, 160, 8, 8, 54⟩,
  ⟨165, 161, 8, 8, 56⟩,
  ⟨165, 164, 6, 8, 52⟩,
  ⟨165, 165, 0, 10, 40⟩,
  ⟨166, 2, 8, 10, 38⟩,
  ⟨166, 4, 8, 10, 38⟩,
  ⟨166, 32, 10, 8, 38⟩,
  ⟨166, 34, 8, 10, 56⟩,
  ⟨166, 36, 8, 8, 56⟩,
  ⟨166, 128, 10, 8, 38⟩,
  ⟨166, 130, 8, 8, 56⟩,
  ⟨166, 132, 8, 10, 56⟩,
  ⟨166, 160, 8, 8, 58⟩,
  ⟨166, 162, 8, 10, 58⟩,
  ⟨166, 164, 8, 10, 58⟩,
  ⟨167, 1, 8, 8, 46⟩,
  ⟨167, 2, 8, 10, 44⟩,
  ⟨167, 4, 8, 8, 46⟩,
  ⟨167, 5, 8, 8, 72⟩,
  ⟨167, 32, 8, 6, 46⟩,
  ⟨167, 33, 8, 8, 70⟩,
  ⟨167, 34, 8, 10, 70⟩,
  ⟨167, 36, 8, 8, 70⟩,
  ⟨167, 37, 8, 8, 80⟩,
  ⟨167, 128, 8, 6, 44⟩,
  ⟨167, 129, 8, 8, 70⟩,
  ⟨167, 130, 8, 8, 70⟩,
  ⟨167, 132, 8, 8, 70⟩,
  ⟨167, 133, 8, 8, 82⟩,
  ⟨167, 160, 8, 6, 70⟩,
  ⟨167, 161, 8, 8, 80⟩,
  ⟨167, 162, 8, 10, 80⟩,
  ⟨167, 164, 8, 8, 78⟩,
  ⟨167, 165, 8, 10, 76⟩,
  ⟨168, 8, 8, 8, 28⟩,
  ⟨168, 32, 8, 8, 28⟩,
  ⟨168, 40, 8, 8, 38⟩,
  ⟨168, 128, 8, 8, 28⟩,
  ⟨168, 136, 8, 8, 36⟩,
  ⟨168, 160, 8, 8, 38⟩,
  ⟨168, 168, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range162Keys : erdos1011PriceS10A5L9Range162Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range162Domain 162 7 := by decide +kernel

theorem erdos1011PriceS10A5L9Range162Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range162Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range162 {R J : Nat}
    (hR : 162 ≤ R ∧ R < 169) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range162Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range162Keys erdos1011PriceS10A5L9Range162Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range162
