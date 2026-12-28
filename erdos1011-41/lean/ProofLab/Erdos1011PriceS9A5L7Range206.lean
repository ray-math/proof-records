import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range206Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 8, 6, 38⟩,
  ⟨206, 4, 6, 8, 38⟩,
  ⟨206, 8, 6, 6, 40⟩,
  ⟨206, 10, 6, 6, 60⟩,
  ⟨206, 64, 8, 4, 38⟩,
  ⟨206, 66, 6, 6, 60⟩,
  ⟨206, 68, 6, 8, 58⟩,
  ⟨206, 72, 6, 6, 58⟩,
  ⟨206, 74, 6, 8, 68⟩,
  ⟨206, 128, 6, 8, 38⟩,
  ⟨206, 130, 6, 8, 58⟩,
  ⟨206, 132, 6, 8, 58⟩,
  ⟨206, 136, 6, 8, 58⟩,
  ⟨206, 138, 6, 8, 68⟩,
  ⟨206, 192, 6, 8, 58⟩,
  ⟨206, 194, 6, 8, 68⟩,
  ⟨206, 196, 4, 8, 68⟩,
  ⟨206, 200, 6, 8, 66⟩,
  ⟨206, 202, 6, 8, 68⟩,
  ⟨207, 1, 6, 6, 36⟩,
  ⟨207, 2, 6, 6, 36⟩,
  ⟨207, 4, 6, 6, 36⟩,
  ⟨207, 5, 4, 6, 60⟩,
  ⟨207, 8, 6, 4, 36⟩,
  ⟨207, 9, 4, 6, 60⟩,
  ⟨207, 10, 4, 6, 60⟩,
  ⟨207, 64, 6, 4, 36⟩,
  ⟨207, 66, 4, 6, 60⟩,
  ⟨207, 68, 4, 6, 60⟩,
  ⟨207, 72, 4, 6, 60⟩,
  ⟨207, 74, 4, 6, 72⟩,
  ⟨207, 128, 6, 6, 36⟩,
  ⟨207, 129, 4, 6, 60⟩,
  ⟨207, 130, 4, 6, 60⟩,
  ⟨207, 132, 4, 6, 60⟩,
  ⟨207, 133, 4, 8, 72⟩,
  ⟨207, 136, 4, 6, 60⟩,
  ⟨207, 137, 4, 8, 72⟩,
  ⟨207, 138, 4, 8, 72⟩,
  ⟨207, 192, 4, 6, 60⟩,
  ⟨207, 194, 4, 8, 72⟩,
  ⟨207, 196, 4, 8, 72⟩,
  ⟨207, 200, 4, 6, 72⟩,
  ⟨207, 202, 4, 8, 78⟩,
  ⟨208, 16, 10, 6, 28⟩,
  ⟨208, 64, 10, 6, 28⟩,
  ⟨208, 80, 10, 8, 36⟩,
  ⟨208, 128, 6, 10, 26⟩,
  ⟨208, 144, 6, 10, 34⟩,
  ⟨208, 192, 6, 10, 34⟩,
  ⟨208, 208, 0, 10, 30⟩,
  ⟨209, 1, 8, 8, 34⟩,
  ⟨209, 16, 8, 6, 32⟩,
  ⟨209, 17, 8, 8, 50⟩,
  ⟨209, 64, 8, 6, 34⟩,
  ⟨209, 80, 8, 8, 50⟩,
  ⟨209, 128, 6, 8, 34⟩,
  ⟨209, 129, 6, 10, 46⟩,
  ⟨209, 144, 6, 8, 48⟩,
  ⟨209, 145, 6, 10, 50⟩,
  ⟨209, 192, 6, 8, 48⟩,
  ⟨209, 208, 6, 10, 52⟩,
  ⟨210, 2, 8, 6, 36⟩,
  ⟨210, 16, 8, 6, 36⟩,
  ⟨210, 18, 8, 6, 52⟩,
  ⟨210, 64, 8, 6, 34⟩,
  ⟨210, 66, 8, 6, 52⟩,
  ⟨210, 80, 8, 6, 52⟩,
  ⟨210, 82, 8, 8, 52⟩,
  ⟨210, 128, 6, 10, 32⟩,
  ⟨210, 130, 6, 10, 46⟩,
  ⟨210, 144, 6, 10, 46⟩,
  ⟨210, 146, 4, 10, 46⟩,
  ⟨210, 192, 6, 8, 48⟩,
  ⟨210, 194, 6, 10, 50⟩,
  ⟨210, 208, 6, 10, 50⟩,
  ⟨210, 210, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L7Range206Keys : erdos1011PriceS9A5L7Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range206Domain 206 5 := by decide +kernel

theorem erdos1011PriceS9A5L7Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 211) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range206Keys erdos1011PriceS9A5L7Range206Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range206
