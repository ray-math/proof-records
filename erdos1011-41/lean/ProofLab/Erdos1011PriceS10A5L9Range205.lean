import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range205Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range205Table : List Erdos1011PriceWitness := [
  ⟨205, 1, 8, 6, 42⟩,
  ⟨205, 4, 8, 8, 44⟩,
  ⟨205, 5, 8, 8, 68⟩,
  ⟨205, 8, 8, 8, 44⟩,
  ⟨205, 9, 8, 8, 68⟩,
  ⟨205, 64, 8, 8, 44⟩,
  ⟨205, 65, 8, 8, 68⟩,
  ⟨205, 68, 8, 8, 70⟩,
  ⟨205, 69, 8, 8, 80⟩,
  ⟨205, 72, 6, 10, 64⟩,
  ⟨205, 73, 6, 8, 74⟩,
  ⟨205, 128, 8, 8, 44⟩,
  ⟨205, 129, 8, 8, 68⟩,
  ⟨205, 132, 8, 8, 68⟩,
  ⟨205, 133, 8, 8, 80⟩,
  ⟨205, 136, 8, 8, 70⟩,
  ⟨205, 137, 8, 8, 80⟩,
  ⟨206, 2, 8, 8, 40⟩,
  ⟨206, 4, 8, 8, 40⟩,
  ⟨206, 8, 8, 8, 40⟩,
  ⟨206, 10, 8, 8, 66⟩,
  ⟨206, 64, 8, 8, 40⟩,
  ⟨206, 66, 8, 8, 66⟩,
  ⟨206, 68, 6, 8, 68⟩,
  ⟨206, 72, 8, 8, 64⟩,
  ⟨206, 74, 6, 8, 78⟩,
  ⟨206, 128, 8, 8, 40⟩,
  ⟨206, 130, 8, 8, 64⟩,
  ⟨206, 132, 6, 8, 68⟩,
  ⟨206, 136, 8, 8, 66⟩,
  ⟨206, 138, 6, 8, 78⟩,
  ⟨207, 1, 8, 6, 46⟩,
  ⟨207, 2, 6, 8, 46⟩,
  ⟨207, 4, 6, 8, 46⟩,
  ⟨207, 5, 6, 8, 72⟩,
  ⟨207, 8, 6, 6, 48⟩,
  ⟨207, 9, 6, 6, 74⟩,
  ⟨207, 10, 6, 8, 72⟩,
  ⟨207, 64, 6, 6, 48⟩,
  ⟨207, 65, 6, 6, 74⟩,
  ⟨207, 66, 6, 8, 72⟩,
  ⟨207, 68, 6, 8, 72⟩,
  ⟨207, 69, 6, 8, 88⟩,
  ⟨207, 72, 6, 8, 72⟩,
  ⟨207, 73, 6, 8, 86⟩,
  ⟨207, 74, 6, 8, 88⟩,
  ⟨207, 128, 8, 6, 46⟩,
  ⟨207, 129, 6, 6, 76⟩,
  ⟨207, 130, 6, 8, 72⟩,
  ⟨207, 132, 6, 8, 72⟩,
  ⟨207, 133, 6, 8, 90⟩,
  ⟨207, 136, 6, 6, 74⟩,
  ⟨207, 137, 6, 8, 90⟩,
  ⟨207, 138, 6, 8, 88⟩,
  ⟨208, 16, 10, 8, 28⟩,
  ⟨208, 64, 10, 8, 30⟩,
  ⟨208, 80, 10, 10, 40⟩,
  ⟨208, 128, 8, 10, 28⟩,
  ⟨208, 144, 8, 10, 38⟩,
  ⟨209, 1, 8, 8, 36⟩,
  ⟨209, 16, 8, 8, 36⟩,
  ⟨209, 17, 8, 8, 52⟩,
  ⟨209, 64, 8, 8, 36⟩,
  ⟨209, 65, 8, 8, 52⟩,
  ⟨209, 80, 8, 10, 54⟩,
  ⟨209, 81, 8, 10, 56⟩,
  ⟨209, 128, 8, 8, 36⟩,
  ⟨209, 129, 8, 10, 54⟩,
  ⟨209, 144, 8, 8, 52⟩,
  ⟨209, 145, 8, 10, 56⟩]

theorem erdos1011PriceS10A5L9Range205Keys : erdos1011PriceS10A5L9Range205Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range205Domain 205 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range205Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range205Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range205 {R J : Nat}
    (hR : 205 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range205Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range205Keys erdos1011PriceS10A5L9Range205Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range205
