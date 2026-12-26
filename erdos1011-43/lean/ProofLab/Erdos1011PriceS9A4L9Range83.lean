import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range83Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 6, 8, 30⟩,
  ⟨83, 2, 6, 8, 30⟩,
  ⟨83, 16, 8, 6, 30⟩,
  ⟨83, 17, 6, 8, 44⟩,
  ⟨83, 18, 6, 6, 44⟩,
  ⟨83, 64, 8, 6, 30⟩,
  ⟨83, 65, 6, 6, 44⟩,
  ⟨83, 66, 6, 8, 44⟩,
  ⟨83, 80, 6, 6, 46⟩,
  ⟨83, 81, 6, 8, 46⟩,
  ⟨83, 82, 6, 8, 46⟩,
  ⟨84, 4, 6, 6, 22⟩,
  ⟨84, 16, 6, 6, 22⟩,
  ⟨84, 20, 6, 6, 30⟩,
  ⟨84, 64, 6, 6, 22⟩,
  ⟨84, 68, 6, 6, 28⟩,
  ⟨84, 80, 6, 6, 30⟩,
  ⟨84, 84, 0, 8, 24⟩,
  ⟨85, 1, 6, 6, 28⟩,
  ⟨85, 4, 6, 6, 28⟩,
  ⟨85, 5, 6, 6, 42⟩,
  ⟨85, 16, 6, 6, 28⟩,
  ⟨85, 17, 6, 6, 40⟩,
  ⟨85, 20, 6, 6, 40⟩,
  ⟨85, 21, 6, 6, 44⟩,
  ⟨85, 64, 6, 6, 28⟩,
  ⟨85, 65, 4, 6, 40⟩,
  ⟨85, 68, 6, 6, 40⟩,
  ⟨85, 69, 4, 6, 40⟩,
  ⟨85, 80, 6, 6, 42⟩,
  ⟨85, 81, 4, 6, 40⟩,
  ⟨85, 84, 6, 6, 44⟩,
  ⟨85, 85, 0, 8, 32⟩,
  ⟨86, 2, 6, 8, 28⟩,
  ⟨86, 4, 6, 6, 30⟩,
  ⟨86, 16, 6, 4, 30⟩,
  ⟨86, 18, 6, 6, 42⟩,
  ⟨86, 20, 6, 6, 44⟩,
  ⟨86, 64, 6, 6, 30⟩,
  ⟨86, 66, 6, 8, 42⟩,
  ⟨86, 68, 6, 6, 42⟩,
  ⟨86, 80, 6, 6, 42⟩,
  ⟨86, 82, 6, 8, 44⟩,
  ⟨86, 84, 6, 8, 46⟩,
  ⟨87, 1, 6, 6, 36⟩,
  ⟨87, 2, 6, 8, 34⟩,
  ⟨87, 4, 6, 6, 36⟩,
  ⟨87, 5, 6, 6, 56⟩,
  ⟨87, 16, 6, 4, 34⟩,
  ⟨87, 17, 6, 6, 54⟩,
  ⟨87, 18, 6, 6, 54⟩,
  ⟨87, 20, 6, 6, 54⟩,
  ⟨87, 21, 6, 6, 64⟩,
  ⟨87, 64, 6, 4, 36⟩,
  ⟨87, 65, 6, 6, 54⟩,
  ⟨87, 66, 4, 8, 54⟩,
  ⟨87, 68, 6, 6, 54⟩,
  ⟨87, 69, 6, 6, 62⟩,
  ⟨87, 80, 6, 4, 54⟩,
  ⟨87, 81, 6, 6, 60⟩,
  ⟨87, 82, 4, 8, 62⟩,
  ⟨87, 84, 6, 6, 62⟩,
  ⟨87, 85, 6, 8, 60⟩,
  ⟨88, 8, 6, 8, 22⟩,
  ⟨88, 16, 8, 6, 24⟩,
  ⟨88, 64, 8, 6, 22⟩,
  ⟨88, 72, 6, 8, 30⟩,
  ⟨88, 80, 8, 8, 32⟩,
  ⟨89, 1, 6, 6, 30⟩,
  ⟨89, 8, 6, 8, 28⟩,
  ⟨89, 9, 6, 8, 40⟩,
  ⟨89, 16, 6, 6, 30⟩,
  ⟨89, 17, 6, 6, 44⟩,
  ⟨89, 64, 6, 6, 30⟩,
  ⟨89, 65, 6, 6, 42⟩,
  ⟨89, 72, 6, 8, 42⟩,
  ⟨89, 73, 6, 8, 42⟩,
  ⟨89, 80, 6, 6, 46⟩,
  ⟨89, 81, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range83Keys : erdos1011PriceS9A4L9Range83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range83Domain 83 7 := by decide +kernel

theorem erdos1011PriceS9A4L9Range83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range83Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 90) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range83Keys erdos1011PriceS9A4L9Range83Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range83
