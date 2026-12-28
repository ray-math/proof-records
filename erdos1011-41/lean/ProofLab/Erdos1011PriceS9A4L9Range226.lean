import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range226Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range226Table : List Erdos1011PriceWitness := [
  ⟨226, 2, 6, 6, 30⟩,
  ⟨226, 32, 6, 6, 30⟩,
  ⟨226, 34, 6, 6, 44⟩,
  ⟨226, 64, 6, 8, 28⟩,
  ⟨226, 66, 6, 8, 42⟩,
  ⟨226, 128, 6, 6, 30⟩,
  ⟨226, 130, 6, 6, 42⟩,
  ⟨226, 160, 6, 8, 44⟩,
  ⟨226, 162, 6, 8, 46⟩,
  ⟨227, 1, 6, 4, 32⟩,
  ⟨227, 2, 6, 6, 32⟩,
  ⟨227, 32, 6, 6, 32⟩,
  ⟨227, 33, 6, 6, 50⟩,
  ⟨227, 34, 6, 6, 52⟩,
  ⟨227, 64, 6, 6, 32⟩,
  ⟨227, 65, 4, 6, 50⟩,
  ⟨227, 66, 4, 8, 48⟩,
  ⟨227, 128, 6, 4, 32⟩,
  ⟨227, 129, 6, 6, 52⟩,
  ⟨227, 130, 6, 6, 50⟩,
  ⟨227, 160, 6, 6, 50⟩,
  ⟨227, 161, 6, 6, 62⟩,
  ⟨227, 162, 4, 6, 60⟩,
  ⟨228, 4, 6, 6, 30⟩,
  ⟨228, 32, 6, 6, 30⟩,
  ⟨228, 36, 6, 6, 42⟩,
  ⟨228, 64, 6, 8, 28⟩,
  ⟨228, 68, 6, 8, 42⟩,
  ⟨228, 128, 6, 6, 30⟩,
  ⟨228, 132, 6, 6, 44⟩,
  ⟨228, 160, 6, 8, 44⟩,
  ⟨228, 164, 6, 8, 46⟩,
  ⟨229, 1, 6, 4, 34⟩,
  ⟨229, 4, 6, 4, 36⟩,
  ⟨229, 5, 6, 4, 54⟩,
  ⟨229, 32, 6, 6, 36⟩,
  ⟨229, 33, 6, 6, 54⟩,
  ⟨229, 36, 6, 6, 54⟩,
  ⟨229, 37, 6, 6, 60⟩,
  ⟨229, 64, 6, 8, 34⟩,
  ⟨229, 65, 6, 6, 54⟩,
  ⟨229, 68, 4, 8, 54⟩,
  ⟨229, 69, 4, 8, 62⟩,
  ⟨229, 128, 6, 6, 36⟩,
  ⟨229, 129, 6, 6, 54⟩,
  ⟨229, 132, 6, 6, 54⟩,
  ⟨229, 133, 6, 6, 62⟩,
  ⟨229, 160, 6, 6, 56⟩,
  ⟨229, 161, 6, 6, 64⟩,
  ⟨229, 164, 6, 6, 62⟩,
  ⟨229, 165, 6, 8, 60⟩,
  ⟨230, 2, 6, 6, 30⟩,
  ⟨230, 4, 6, 6, 30⟩,
  ⟨230, 32, 6, 6, 30⟩,
  ⟨230, 34, 6, 6, 50⟩,
  ⟨230, 36, 6, 6, 48⟩,
  ⟨230, 64, 6, 6, 30⟩,
  ⟨230, 66, 4, 6, 52⟩,
  ⟨230, 68, 4, 6, 52⟩,
  ⟨230, 128, 6, 6, 30⟩,
  ⟨230, 130, 6, 6, 48⟩,
  ⟨230, 132, 6, 6, 50⟩,
  ⟨230, 160, 6, 6, 50⟩,
  ⟨230, 162, 4, 6, 60⟩,
  ⟨230, 164, 4, 6, 60⟩]

theorem erdos1011PriceS9A4L9Range226Keys : erdos1011PriceS9A4L9Range226Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range226Domain 226 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range226Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range226Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range226 {R J : Nat}
    (hR : 226 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range226Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range226Keys erdos1011PriceS9A4L9Range226Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range226
