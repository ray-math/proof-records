import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range250J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 210))
def erdos1011PriceN41FreshS8L5Range250J0Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 4, 0, 28⟩,
  ⟨250, 8, 4, 2, 30⟩,
  ⟨250, 10, 4, 2, 46⟩,
  ⟨250, 16, 4, 2, 30⟩,
  ⟨250, 18, 4, 2, 46⟩,
  ⟨250, 32, 4, 4, 30⟩,
  ⟨250, 34, 4, 4, 46⟩,
  ⟨250, 40, 4, 4, 48⟩,
  ⟨250, 42, 3, 5, 58⟩,
  ⟨250, 48, 4, 4, 48⟩,
  ⟨250, 50, 3, 5, 58⟩,
  ⟨250, 64, 4, 4, 30⟩,
  ⟨250, 66, 4, 4, 46⟩,
  ⟨250, 72, 4, 4, 48⟩,
  ⟨250, 74, 3, 5, 58⟩,
  ⟨250, 80, 4, 4, 48⟩,
  ⟨250, 82, 3, 5, 58⟩,
  ⟨250, 96, 3, 6, 46⟩,
  ⟨250, 98, 3, 6, 55⟩,
  ⟨250, 104, 2, 8, 54⟩,
  ⟨250, 106, 2, 8, 60⟩,
  ⟨250, 112, 2, 8, 54⟩,
  ⟨250, 114, 2, 8, 60⟩,
  ⟨250, 128, 4, 4, 30⟩,
  ⟨250, 130, 4, 4, 46⟩,
  ⟨250, 136, 4, 4, 48⟩,
  ⟨250, 138, 3, 5, 58⟩,
  ⟨250, 144, 4, 4, 48⟩,
  ⟨250, 146, 3, 5, 58⟩,
  ⟨250, 160, 3, 6, 46⟩,
  ⟨250, 162, 3, 6, 55⟩,
  ⟨250, 168, 2, 8, 54⟩,
  ⟨250, 170, 2, 8, 60⟩,
  ⟨250, 176, 2, 8, 54⟩,
  ⟨250, 178, 2, 8, 60⟩,
  ⟨250, 192, 3, 6, 46⟩,
  ⟨250, 194, 3, 6, 55⟩,
  ⟨250, 200, 2, 8, 54⟩,
  ⟨250, 202, 2, 8, 60⟩,
  ⟨250, 208, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range250J0Keys : erdos1011PriceN41FreshS8L5Range250J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range250J0Domain 250 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range250J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range250J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range250J0 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 210)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range250J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range250J0Keys erdos1011PriceN41FreshS8L5Range250J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range250J0

end ProofLab.Erdos1011N41
