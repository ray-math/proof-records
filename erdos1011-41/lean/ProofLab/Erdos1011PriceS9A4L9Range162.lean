import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range162Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range162Table : List Erdos1011PriceWitness := [
  ⟨162, 2, 6, 8, 22⟩,
  ⟨162, 32, 8, 6, 22⟩,
  ⟨162, 34, 6, 8, 30⟩,
  ⟨162, 128, 6, 6, 24⟩,
  ⟨162, 130, 6, 8, 28⟩,
  ⟨162, 160, 6, 8, 32⟩,
  ⟨162, 162, 0, 8, 24⟩,
  ⟨163, 1, 6, 6, 30⟩,
  ⟨163, 2, 6, 8, 28⟩,
  ⟨163, 32, 6, 6, 30⟩,
  ⟨163, 33, 6, 6, 42⟩,
  ⟨163, 34, 6, 8, 42⟩,
  ⟨163, 128, 6, 4, 30⟩,
  ⟨163, 129, 6, 6, 44⟩,
  ⟨163, 130, 6, 6, 42⟩,
  ⟨163, 160, 6, 6, 42⟩,
  ⟨163, 161, 6, 8, 46⟩,
  ⟨163, 162, 6, 8, 44⟩,
  ⟨164, 4, 6, 8, 22⟩,
  ⟨164, 32, 6, 6, 24⟩,
  ⟨164, 36, 6, 8, 28⟩,
  ⟨164, 128, 8, 6, 22⟩,
  ⟨164, 132, 6, 8, 30⟩,
  ⟨164, 160, 6, 8, 32⟩,
  ⟨164, 164, 0, 8, 24⟩,
  ⟨165, 1, 6, 6, 28⟩,
  ⟨165, 4, 6, 6, 28⟩,
  ⟨165, 5, 6, 6, 42⟩,
  ⟨165, 32, 6, 6, 28⟩,
  ⟨165, 33, 6, 6, 40⟩,
  ⟨165, 36, 4, 6, 40⟩,
  ⟨165, 37, 4, 6, 40⟩,
  ⟨165, 128, 6, 6, 28⟩,
  ⟨165, 129, 6, 6, 40⟩,
  ⟨165, 132, 6, 6, 40⟩,
  ⟨165, 133, 6, 6, 44⟩,
  ⟨165, 160, 6, 6, 42⟩,
  ⟨165, 161, 6, 6, 44⟩,
  ⟨165, 164, 4, 6, 40⟩,
  ⟨165, 165, 0, 8, 32⟩,
  ⟨166, 2, 6, 8, 30⟩,
  ⟨166, 4, 6, 8, 30⟩,
  ⟨166, 32, 8, 6, 30⟩,
  ⟨166, 34, 6, 8, 44⟩,
  ⟨166, 36, 6, 6, 44⟩,
  ⟨166, 128, 8, 6, 30⟩,
  ⟨166, 130, 6, 6, 44⟩,
  ⟨166, 132, 6, 8, 44⟩,
  ⟨166, 160, 6, 6, 46⟩,
  ⟨166, 162, 6, 8, 46⟩,
  ⟨166, 164, 6, 8, 46⟩,
  ⟨167, 1, 6, 6, 36⟩,
  ⟨167, 2, 6, 8, 34⟩,
  ⟨167, 4, 6, 6, 36⟩,
  ⟨167, 5, 6, 6, 56⟩,
  ⟨167, 32, 6, 4, 36⟩,
  ⟨167, 33, 6, 6, 54⟩,
  ⟨167, 34, 4, 8, 54⟩,
  ⟨167, 36, 6, 6, 54⟩,
  ⟨167, 37, 6, 6, 62⟩,
  ⟨167, 128, 6, 4, 34⟩,
  ⟨167, 129, 6, 6, 54⟩,
  ⟨167, 130, 6, 6, 54⟩,
  ⟨167, 132, 6, 6, 54⟩,
  ⟨167, 133, 6, 6, 64⟩,
  ⟨167, 160, 6, 4, 54⟩,
  ⟨167, 161, 6, 6, 62⟩,
  ⟨167, 162, 4, 8, 62⟩,
  ⟨167, 164, 6, 6, 60⟩,
  ⟨167, 165, 6, 8, 60⟩,
  ⟨168, 8, 6, 6, 22⟩,
  ⟨168, 32, 6, 6, 22⟩,
  ⟨168, 40, 6, 6, 30⟩,
  ⟨168, 128, 6, 6, 22⟩,
  ⟨168, 136, 6, 6, 28⟩,
  ⟨168, 160, 6, 6, 30⟩,
  ⟨168, 168, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L9Range162Keys : erdos1011PriceS9A4L9Range162Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range162Domain 162 7 := by decide +kernel

theorem erdos1011PriceS9A4L9Range162Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range162Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range162 {R J : Nat}
    (hR : 162 ≤ R ∧ R < 169) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range162Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range162Keys erdos1011PriceS9A4L9Range162Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range162
