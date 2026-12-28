import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range245J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 212))
def erdos1011PriceN41FreshS8L5Range245J0Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 4, 2, 30⟩,
  ⟨245, 4, 4, 0, 28⟩,
  ⟨245, 5, 4, 2, 46⟩,
  ⟨245, 16, 4, 2, 30⟩,
  ⟨245, 20, 4, 2, 46⟩,
  ⟨245, 32, 4, 4, 30⟩,
  ⟨245, 33, 4, 4, 48⟩,
  ⟨245, 36, 4, 4, 46⟩,
  ⟨245, 37, 3, 5, 58⟩,
  ⟨245, 48, 4, 4, 48⟩,
  ⟨245, 52, 3, 5, 58⟩,
  ⟨245, 64, 4, 4, 30⟩,
  ⟨245, 65, 4, 4, 48⟩,
  ⟨245, 68, 4, 4, 46⟩,
  ⟨245, 69, 3, 5, 58⟩,
  ⟨245, 80, 4, 4, 48⟩,
  ⟨245, 84, 3, 5, 58⟩,
  ⟨245, 96, 3, 6, 46⟩,
  ⟨245, 97, 2, 8, 54⟩,
  ⟨245, 100, 3, 6, 55⟩,
  ⟨245, 101, 2, 8, 60⟩,
  ⟨245, 112, 2, 8, 54⟩,
  ⟨245, 116, 2, 8, 60⟩,
  ⟨245, 128, 4, 4, 30⟩,
  ⟨245, 129, 4, 4, 48⟩,
  ⟨245, 132, 4, 4, 46⟩,
  ⟨245, 133, 3, 5, 58⟩,
  ⟨245, 144, 4, 4, 48⟩,
  ⟨245, 148, 3, 5, 58⟩,
  ⟨245, 160, 3, 6, 46⟩,
  ⟨245, 161, 2, 8, 54⟩,
  ⟨245, 164, 3, 6, 55⟩,
  ⟨245, 165, 2, 8, 60⟩,
  ⟨245, 176, 2, 8, 54⟩,
  ⟨245, 180, 2, 8, 60⟩,
  ⟨245, 192, 3, 6, 46⟩,
  ⟨245, 193, 2, 8, 54⟩,
  ⟨245, 196, 3, 6, 55⟩,
  ⟨245, 197, 2, 8, 60⟩,
  ⟨245, 208, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range245J0Keys : erdos1011PriceN41FreshS8L5Range245J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range245J0Domain 245 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range245J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range245J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range245J0 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 212)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range245J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range245J0Keys erdos1011PriceN41FreshS8L5Range245J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range245J0

end ProofLab.Erdos1011N41
