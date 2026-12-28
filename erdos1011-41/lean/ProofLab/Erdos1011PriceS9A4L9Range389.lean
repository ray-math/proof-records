import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range389Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range389Table : List Erdos1011PriceWitness := [
  ⟨389, 1, 8, 6, 30⟩,
  ⟨389, 4, 8, 4, 30⟩,
  ⟨389, 5, 6, 6, 46⟩,
  ⟨389, 128, 6, 6, 32⟩,
  ⟨389, 129, 6, 6, 46⟩,
  ⟨389, 132, 6, 6, 44⟩,
  ⟨389, 133, 6, 8, 48⟩,
  ⟨389, 256, 6, 8, 28⟩,
  ⟨389, 260, 6, 8, 42⟩,
  ⟨390, 2, 6, 6, 28⟩,
  ⟨390, 4, 6, 6, 28⟩,
  ⟨390, 128, 6, 6, 28⟩,
  ⟨390, 130, 6, 6, 42⟩,
  ⟨390, 132, 6, 8, 40⟩,
  ⟨390, 256, 6, 6, 28⟩,
  ⟨390, 258, 6, 8, 44⟩,
  ⟨390, 260, 6, 6, 42⟩,
  ⟨391, 1, 6, 6, 30⟩,
  ⟨391, 2, 6, 6, 30⟩,
  ⟨391, 4, 6, 4, 30⟩,
  ⟨391, 5, 6, 6, 50⟩,
  ⟨391, 128, 6, 4, 30⟩,
  ⟨391, 129, 6, 6, 50⟩,
  ⟨391, 130, 6, 6, 50⟩,
  ⟨391, 132, 6, 6, 48⟩,
  ⟨391, 133, 4, 8, 60⟩,
  ⟨391, 256, 6, 6, 30⟩,
  ⟨391, 258, 4, 8, 50⟩,
  ⟨391, 260, 6, 6, 50⟩,
  ⟨392, 8, 8, 6, 22⟩,
  ⟨392, 128, 6, 8, 24⟩,
  ⟨392, 136, 6, 8, 32⟩,
  ⟨392, 256, 6, 8, 24⟩,
  ⟨392, 264, 6, 8, 32⟩,
  ⟨393, 1, 6, 6, 30⟩,
  ⟨393, 8, 6, 6, 30⟩,
  ⟨393, 9, 6, 6, 42⟩,
  ⟨393, 128, 6, 6, 30⟩,
  ⟨393, 129, 6, 8, 44⟩,
  ⟨393, 136, 6, 6, 44⟩,
  ⟨393, 137, 6, 8, 46⟩,
  ⟨393, 256, 6, 8, 28⟩,
  ⟨393, 264, 6, 8, 42⟩,
  ⟨394, 2, 6, 4, 30⟩,
  ⟨394, 8, 6, 6, 30⟩,
  ⟨394, 10, 6, 6, 42⟩,
  ⟨394, 128, 6, 8, 28⟩,
  ⟨394, 130, 6, 6, 42⟩,
  ⟨394, 136, 6, 8, 42⟩,
  ⟨394, 138, 6, 8, 44⟩,
  ⟨394, 256, 6, 6, 30⟩,
  ⟨394, 258, 6, 6, 44⟩,
  ⟨394, 264, 6, 6, 42⟩,
  ⟨394, 266, 6, 8, 46⟩,
  ⟨395, 1, 6, 6, 34⟩,
  ⟨395, 2, 6, 4, 34⟩,
  ⟨395, 8, 6, 4, 32⟩,
  ⟨395, 9, 6, 6, 52⟩,
  ⟨395, 10, 6, 6, 52⟩,
  ⟨395, 128, 6, 6, 34⟩,
  ⟨395, 129, 4, 8, 54⟩,
  ⟨395, 130, 6, 6, 52⟩,
  ⟨395, 136, 6, 6, 52⟩,
  ⟨395, 137, 4, 8, 62⟩,
  ⟨395, 138, 6, 6, 60⟩,
  ⟨395, 256, 6, 6, 34⟩,
  ⟨395, 258, 6, 6, 54⟩,
  ⟨395, 264, 6, 6, 52⟩,
  ⟨395, 266, 6, 8, 62⟩,
  ⟨396, 4, 6, 6, 28⟩,
  ⟨396, 8, 6, 6, 28⟩,
  ⟨396, 128, 6, 6, 28⟩,
  ⟨396, 132, 6, 8, 42⟩,
  ⟨396, 136, 6, 6, 44⟩,
  ⟨396, 256, 6, 6, 28⟩,
  ⟨396, 260, 6, 8, 40⟩,
  ⟨396, 264, 6, 8, 42⟩]

theorem erdos1011PriceS9A4L9Range389Keys : erdos1011PriceS9A4L9Range389Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range389Domain 389 8 := by decide +kernel

theorem erdos1011PriceS9A4L9Range389Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range389Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range389 {R J : Nat}
    (hR : 389 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range389Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range389Keys erdos1011PriceS9A4L9Range389Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range389
