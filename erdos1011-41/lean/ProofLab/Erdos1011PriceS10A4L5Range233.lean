import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range233Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range233Table : List Erdos1011PriceWitness := [
  ⟨233, 1, 8, 6, 40⟩,
  ⟨233, 8, 8, 6, 40⟩,
  ⟨233, 9, 8, 8, 64⟩,
  ⟨233, 32, 8, 8, 40⟩,
  ⟨233, 33, 8, 8, 64⟩,
  ⟨233, 40, 8, 8, 64⟩,
  ⟨233, 41, 8, 8, 72⟩,
  ⟨233, 64, 8, 8, 40⟩,
  ⟨233, 65, 8, 8, 64⟩,
  ⟨233, 72, 8, 8, 64⟩,
  ⟨233, 73, 8, 8, 72⟩,
  ⟨233, 96, 8, 8, 64⟩,
  ⟨233, 97, 8, 8, 72⟩,
  ⟨233, 104, 8, 8, 72⟩,
  ⟨233, 105, 8, 8, 64⟩,
  ⟨233, 128, 8, 8, 40⟩,
  ⟨233, 129, 8, 8, 64⟩,
  ⟨233, 136, 8, 8, 64⟩,
  ⟨233, 137, 8, 8, 72⟩,
  ⟨233, 160, 8, 8, 64⟩,
  ⟨233, 161, 8, 8, 72⟩,
  ⟨233, 168, 8, 8, 72⟩,
  ⟨233, 169, 8, 8, 64⟩,
  ⟨233, 192, 8, 8, 64⟩,
  ⟨233, 193, 8, 8, 72⟩,
  ⟨233, 200, 8, 8, 72⟩,
  ⟨233, 201, 8, 8, 64⟩,
  ⟨233, 224, 6, 8, 64⟩,
  ⟨233, 225, 4, 8, 58⟩,
  ⟨233, 232, 4, 8, 58⟩,
  ⟨234, 2, 8, 6, 40⟩,
  ⟨234, 8, 8, 6, 40⟩,
  ⟨234, 10, 8, 8, 64⟩,
  ⟨234, 32, 8, 8, 40⟩,
  ⟨234, 34, 8, 8, 64⟩,
  ⟨234, 40, 8, 8, 64⟩,
  ⟨234, 42, 8, 8, 72⟩,
  ⟨234, 64, 8, 8, 40⟩,
  ⟨234, 66, 8, 8, 64⟩,
  ⟨234, 72, 8, 8, 64⟩,
  ⟨234, 74, 8, 8, 72⟩,
  ⟨234, 96, 8, 8, 64⟩,
  ⟨234, 98, 8, 8, 72⟩,
  ⟨234, 104, 8, 8, 72⟩,
  ⟨234, 106, 8, 8, 64⟩,
  ⟨234, 128, 8, 8, 40⟩,
  ⟨234, 130, 8, 8, 64⟩,
  ⟨234, 136, 8, 8, 64⟩,
  ⟨234, 138, 8, 8, 72⟩,
  ⟨234, 160, 8, 8, 64⟩,
  ⟨234, 162, 8, 8, 72⟩,
  ⟨234, 168, 8, 8, 72⟩,
  ⟨234, 170, 8, 8, 64⟩,
  ⟨234, 192, 8, 8, 64⟩,
  ⟨234, 194, 8, 8, 72⟩,
  ⟨234, 200, 8, 8, 72⟩,
  ⟨234, 202, 8, 8, 64⟩,
  ⟨234, 224, 6, 8, 64⟩,
  ⟨234, 226, 4, 8, 58⟩,
  ⟨234, 232, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range233Keys : erdos1011PriceS10A4L5Range233Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range233Domain 233 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range233Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range233Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range233 {R J : Nat}
    (hR : 233 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range233Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range233Keys erdos1011PriceS10A4L5Range233Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range233
