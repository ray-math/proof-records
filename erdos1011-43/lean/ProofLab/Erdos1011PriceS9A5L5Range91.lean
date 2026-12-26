import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range91Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range91Table : List Erdos1011PriceWitness := [
  ⟨91, 1, 8, 8, 46⟩,
  ⟨91, 2, 8, 6, 46⟩,
  ⟨91, 8, 8, 6, 46⟩,
  ⟨91, 9, 8, 8, 72⟩,
  ⟨91, 10, 8, 8, 72⟩,
  ⟨91, 16, 8, 8, 46⟩,
  ⟨91, 18, 8, 8, 72⟩,
  ⟨91, 64, 8, 8, 46⟩,
  ⟨91, 65, 8, 10, 70⟩,
  ⟨91, 66, 8, 8, 72⟩,
  ⟨91, 72, 8, 8, 72⟩,
  ⟨91, 73, 6, 10, 80⟩,
  ⟨91, 74, 8, 10, 82⟩,
  ⟨91, 80, 8, 10, 70⟩,
  ⟨91, 82, 6, 10, 80⟩,
  ⟨92, 4, 10, 8, 40⟩,
  ⟨92, 8, 10, 10, 40⟩,
  ⟨92, 16, 10, 8, 40⟩,
  ⟨92, 20, 8, 10, 60⟩,
  ⟨92, 64, 10, 10, 40⟩,
  ⟨92, 68, 8, 10, 58⟩,
  ⟨92, 72, 8, 10, 56⟩,
  ⟨92, 80, 8, 10, 58⟩,
  ⟨92, 84, 8, 10, 58⟩,
  ⟨93, 1, 8, 6, 46⟩,
  ⟨93, 4, 8, 6, 46⟩,
  ⟨93, 5, 8, 8, 72⟩,
  ⟨93, 8, 8, 8, 46⟩,
  ⟨93, 9, 8, 8, 72⟩,
  ⟨93, 16, 8, 8, 46⟩,
  ⟨93, 20, 8, 8, 72⟩,
  ⟨93, 64, 8, 8, 46⟩,
  ⟨93, 65, 8, 8, 72⟩,
  ⟨93, 68, 8, 8, 72⟩,
  ⟨93, 69, 8, 10, 82⟩,
  ⟨93, 72, 8, 10, 70⟩,
  ⟨93, 73, 6, 10, 80⟩,
  ⟨93, 80, 8, 10, 70⟩,
  ⟨93, 84, 6, 10, 80⟩,
  ⟨94, 2, 8, 6, 46⟩,
  ⟨94, 4, 8, 8, 46⟩,
  ⟨94, 8, 8, 8, 46⟩,
  ⟨94, 10, 8, 8, 72⟩,
  ⟨94, 16, 8, 6, 46⟩,
  ⟨94, 18, 8, 8, 72⟩,
  ⟨94, 20, 8, 8, 72⟩,
  ⟨94, 64, 8, 8, 46⟩,
  ⟨94, 66, 8, 8, 72⟩,
  ⟨94, 68, 8, 10, 70⟩,
  ⟨94, 72, 8, 10, 70⟩,
  ⟨94, 74, 6, 10, 80⟩,
  ⟨94, 80, 8, 8, 72⟩,
  ⟨94, 82, 8, 10, 82⟩,
  ⟨94, 84, 6, 10, 80⟩,
  ⟨95, 1, 6, 6, 48⟩,
  ⟨95, 2, 6, 6, 48⟩,
  ⟨95, 4, 6, 6, 48⟩,
  ⟨95, 5, 6, 8, 74⟩,
  ⟨95, 8, 6, 6, 48⟩,
  ⟨95, 9, 6, 8, 74⟩,
  ⟨95, 10, 6, 8, 74⟩,
  ⟨95, 16, 6, 6, 48⟩,
  ⟨95, 18, 6, 8, 74⟩,
  ⟨95, 20, 6, 8, 74⟩,
  ⟨95, 64, 6, 6, 48⟩,
  ⟨95, 65, 6, 8, 74⟩,
  ⟨95, 66, 6, 8, 74⟩,
  ⟨95, 68, 6, 8, 74⟩,
  ⟨95, 69, 6, 10, 90⟩,
  ⟨95, 72, 6, 8, 74⟩,
  ⟨95, 73, 6, 10, 90⟩,
  ⟨95, 74, 6, 10, 90⟩,
  ⟨95, 80, 6, 8, 74⟩,
  ⟨95, 82, 6, 10, 90⟩,
  ⟨95, 84, 6, 10, 90⟩,
  ⟨96, 32, 10, 10, 20⟩,
  ⟨96, 64, 10, 10, 20⟩,
  ⟨96, 96, 0, 10, 20⟩]

theorem erdos1011PriceS9A5L5Range91Keys : erdos1011PriceS9A5L5Range91Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range91Domain 91 6 := by decide +kernel

theorem erdos1011PriceS9A5L5Range91Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range91Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range91 {R J : Nat}
    (hR : 91 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range91Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range91Keys erdos1011PriceS9A5L5Range91Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range91
