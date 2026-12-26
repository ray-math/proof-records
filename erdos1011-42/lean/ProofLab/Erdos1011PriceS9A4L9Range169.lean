import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range169Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range169Table : List Erdos1011PriceWitness := [
  ⟨169, 1, 6, 6, 28⟩,
  ⟨169, 8, 6, 6, 28⟩,
  ⟨169, 9, 4, 6, 40⟩,
  ⟨169, 32, 6, 6, 28⟩,
  ⟨169, 33, 6, 6, 40⟩,
  ⟨169, 40, 6, 6, 42⟩,
  ⟨169, 41, 4, 6, 40⟩,
  ⟨169, 128, 6, 6, 28⟩,
  ⟨169, 129, 6, 6, 42⟩,
  ⟨169, 136, 6, 6, 40⟩,
  ⟨169, 137, 4, 6, 40⟩,
  ⟨169, 160, 6, 6, 40⟩,
  ⟨169, 161, 6, 6, 44⟩,
  ⟨169, 168, 6, 6, 44⟩,
  ⟨169, 169, 0, 8, 32⟩,
  ⟨170, 2, 6, 6, 28⟩,
  ⟨170, 8, 6, 6, 28⟩,
  ⟨170, 10, 6, 6, 42⟩,
  ⟨170, 32, 6, 6, 28⟩,
  ⟨170, 34, 6, 6, 40⟩,
  ⟨170, 40, 6, 6, 40⟩,
  ⟨170, 42, 6, 6, 44⟩,
  ⟨170, 128, 6, 6, 28⟩,
  ⟨170, 130, 4, 6, 40⟩,
  ⟨170, 136, 6, 6, 40⟩,
  ⟨170, 138, 4, 6, 40⟩,
  ⟨170, 160, 6, 6, 42⟩,
  ⟨170, 162, 4, 6, 40⟩,
  ⟨170, 168, 6, 6, 44⟩,
  ⟨170, 170, 0, 8, 32⟩,
  ⟨171, 1, 6, 6, 34⟩,
  ⟨171, 2, 6, 6, 34⟩,
  ⟨171, 8, 6, 4, 34⟩,
  ⟨171, 9, 4, 6, 52⟩,
  ⟨171, 10, 4, 6, 54⟩,
  ⟨171, 32, 6, 4, 34⟩,
  ⟨171, 33, 4, 6, 52⟩,
  ⟨171, 34, 4, 6, 52⟩,
  ⟨171, 40, 6, 6, 52⟩,
  ⟨171, 41, 4, 6, 56⟩,
  ⟨171, 42, 4, 6, 60⟩,
  ⟨171, 128, 6, 4, 34⟩,
  ⟨171, 129, 4, 6, 54⟩,
  ⟨171, 130, 4, 6, 52⟩,
  ⟨171, 136, 6, 4, 52⟩,
  ⟨171, 137, 4, 6, 58⟩,
  ⟨171, 138, 4, 6, 58⟩,
  ⟨171, 160, 6, 6, 52⟩,
  ⟨171, 161, 4, 6, 60⟩,
  ⟨171, 162, 4, 6, 56⟩,
  ⟨171, 168, 6, 6, 58⟩,
  ⟨171, 169, 4, 6, 58⟩,
  ⟨171, 170, 4, 6, 58⟩,
  ⟨172, 4, 6, 8, 28⟩,
  ⟨172, 8, 6, 6, 30⟩,
  ⟨172, 32, 6, 4, 30⟩,
  ⟨172, 36, 6, 6, 42⟩,
  ⟨172, 40, 6, 6, 44⟩,
  ⟨172, 128, 6, 6, 30⟩,
  ⟨172, 132, 6, 8, 42⟩,
  ⟨172, 136, 6, 6, 42⟩,
  ⟨172, 160, 6, 6, 42⟩,
  ⟨172, 164, 6, 8, 44⟩,
  ⟨172, 168, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range169Keys : erdos1011PriceS9A4L9Range169Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range169Domain 169 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range169Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range169Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range169 {R J : Nat}
    (hR : 169 ≤ R ∧ R < 173) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range169Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range169Keys erdos1011PriceS9A4L9Range169Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range169
