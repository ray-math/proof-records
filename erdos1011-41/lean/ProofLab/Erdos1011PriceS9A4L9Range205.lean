import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range205Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range205Table : List Erdos1011PriceWitness := [
  ⟨205, 1, 6, 4, 32⟩,
  ⟨205, 4, 6, 6, 34⟩,
  ⟨205, 5, 6, 6, 52⟩,
  ⟨205, 8, 6, 6, 34⟩,
  ⟨205, 9, 6, 6, 52⟩,
  ⟨205, 64, 6, 6, 34⟩,
  ⟨205, 65, 6, 6, 52⟩,
  ⟨205, 68, 4, 6, 54⟩,
  ⟨205, 69, 4, 6, 62⟩,
  ⟨205, 72, 4, 8, 48⟩,
  ⟨205, 73, 4, 6, 56⟩,
  ⟨205, 128, 6, 6, 34⟩,
  ⟨205, 129, 6, 6, 52⟩,
  ⟨205, 132, 6, 6, 52⟩,
  ⟨205, 133, 6, 6, 62⟩,
  ⟨205, 136, 4, 6, 54⟩,
  ⟨205, 137, 4, 6, 62⟩,
  ⟨206, 2, 6, 6, 30⟩,
  ⟨206, 4, 6, 6, 30⟩,
  ⟨206, 8, 6, 6, 30⟩,
  ⟨206, 10, 6, 6, 50⟩,
  ⟨206, 64, 6, 6, 30⟩,
  ⟨206, 66, 6, 6, 50⟩,
  ⟨206, 68, 4, 6, 52⟩,
  ⟨206, 72, 6, 6, 48⟩,
  ⟨206, 74, 4, 6, 60⟩,
  ⟨206, 128, 6, 6, 30⟩,
  ⟨206, 130, 6, 6, 48⟩,
  ⟨206, 132, 4, 6, 52⟩,
  ⟨206, 136, 6, 6, 50⟩,
  ⟨206, 138, 4, 6, 60⟩,
  ⟨207, 1, 6, 4, 34⟩,
  ⟨207, 2, 4, 6, 34⟩,
  ⟨207, 4, 4, 6, 34⟩,
  ⟨207, 5, 4, 6, 52⟩,
  ⟨207, 8, 4, 4, 36⟩,
  ⟨207, 9, 4, 4, 54⟩,
  ⟨207, 10, 4, 6, 52⟩,
  ⟨207, 64, 4, 4, 36⟩,
  ⟨207, 65, 4, 4, 54⟩,
  ⟨207, 66, 4, 6, 52⟩,
  ⟨207, 68, 4, 6, 52⟩,
  ⟨207, 69, 4, 6, 64⟩,
  ⟨207, 72, 4, 6, 52⟩,
  ⟨207, 73, 4, 6, 62⟩,
  ⟨207, 74, 3, 6, 64⟩,
  ⟨207, 128, 6, 4, 34⟩,
  ⟨207, 129, 4, 4, 56⟩,
  ⟨207, 130, 4, 6, 52⟩,
  ⟨207, 132, 4, 6, 52⟩,
  ⟨207, 133, 4, 6, 66⟩,
  ⟨207, 136, 4, 4, 54⟩,
  ⟨207, 137, 4, 6, 66⟩,
  ⟨207, 138, 4, 6, 64⟩,
  ⟨208, 16, 8, 6, 22⟩,
  ⟨208, 64, 8, 6, 24⟩,
  ⟨208, 80, 8, 8, 32⟩,
  ⟨208, 128, 6, 8, 22⟩,
  ⟨208, 144, 6, 8, 30⟩,
  ⟨209, 1, 6, 6, 28⟩,
  ⟨209, 16, 6, 6, 28⟩,
  ⟨209, 17, 6, 6, 40⟩,
  ⟨209, 64, 6, 6, 28⟩,
  ⟨209, 65, 6, 6, 40⟩,
  ⟨209, 80, 6, 8, 42⟩,
  ⟨209, 81, 6, 8, 44⟩,
  ⟨209, 128, 6, 6, 28⟩,
  ⟨209, 129, 6, 8, 42⟩,
  ⟨209, 144, 6, 6, 40⟩,
  ⟨209, 145, 6, 8, 44⟩]

theorem erdos1011PriceS9A4L9Range205Keys : erdos1011PriceS9A4L9Range205Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range205Domain 205 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range205Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range205Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range205 {R J : Nat}
    (hR : 205 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range205Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range205Keys erdos1011PriceS9A4L9Range205Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range205
