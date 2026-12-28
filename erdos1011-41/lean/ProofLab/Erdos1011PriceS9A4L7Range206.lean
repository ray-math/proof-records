import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range206Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range206Table : List Erdos1011PriceWitness := [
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
  ⟨206, 132, 6, 8, 54⟩,
  ⟨206, 136, 6, 8, 56⟩,
  ⟨206, 138, 6, 8, 64⟩,
  ⟨206, 192, 6, 8, 58⟩,
  ⟨206, 194, 6, 8, 66⟩,
  ⟨206, 196, 4, 8, 62⟩,
  ⟨206, 200, 6, 8, 64⟩,
  ⟨206, 202, 6, 8, 60⟩,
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
  ⟨207, 133, 4, 8, 68⟩,
  ⟨207, 136, 4, 6, 60⟩,
  ⟨207, 137, 4, 8, 70⟩,
  ⟨207, 138, 4, 8, 70⟩,
  ⟨207, 192, 4, 6, 60⟩,
  ⟨207, 194, 4, 8, 70⟩,
  ⟨207, 196, 4, 8, 70⟩,
  ⟨207, 200, 4, 6, 72⟩,
  ⟨207, 202, 4, 8, 72⟩,
  ⟨208, 16, 8, 6, 24⟩,
  ⟨208, 64, 8, 6, 24⟩,
  ⟨208, 80, 8, 8, 32⟩,
  ⟨208, 128, 6, 8, 24⟩,
  ⟨208, 144, 6, 8, 30⟩,
  ⟨208, 192, 6, 8, 30⟩,
  ⟨208, 208, 0, 8, 24⟩,
  ⟨209, 1, 8, 8, 32⟩,
  ⟨209, 16, 8, 6, 30⟩,
  ⟨209, 17, 8, 8, 48⟩,
  ⟨209, 64, 8, 6, 32⟩,
  ⟨209, 80, 8, 8, 48⟩,
  ⟨209, 128, 6, 8, 32⟩,
  ⟨209, 129, 6, 8, 42⟩,
  ⟨209, 144, 6, 8, 46⟩,
  ⟨209, 145, 6, 8, 44⟩,
  ⟨209, 192, 6, 8, 44⟩,
  ⟨209, 208, 6, 8, 46⟩,
  ⟨210, 2, 8, 6, 32⟩,
  ⟨210, 16, 8, 6, 32⟩,
  ⟨210, 18, 8, 6, 48⟩,
  ⟨210, 64, 8, 6, 30⟩,
  ⟨210, 66, 8, 6, 48⟩,
  ⟨210, 80, 8, 6, 48⟩,
  ⟨210, 82, 8, 8, 48⟩,
  ⟨210, 128, 6, 8, 30⟩,
  ⟨210, 130, 6, 8, 42⟩,
  ⟨210, 144, 6, 8, 42⟩,
  ⟨210, 146, 4, 8, 40⟩,
  ⟨210, 192, 6, 8, 44⟩,
  ⟨210, 194, 6, 8, 44⟩,
  ⟨210, 208, 6, 8, 44⟩,
  ⟨210, 210, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L7Range206Keys : erdos1011PriceS9A4L7Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range206Domain 206 5 := by decide +kernel

theorem erdos1011PriceS9A4L7Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 211) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range206Keys erdos1011PriceS9A4L7Range206Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range206
