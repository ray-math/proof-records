import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range832Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range832Table : List Erdos1011PriceWitness := [
  ⟨832, 64, 10, 10, 30⟩,
  ⟨832, 256, 10, 10, 30⟩,
  ⟨832, 320, 10, 10, 40⟩,
  ⟨832, 512, 10, 10, 30⟩,
  ⟨832, 576, 10, 10, 40⟩,
  ⟨832, 768, 10, 10, 40⟩,
  ⟨832, 832, 0, 10, 30⟩,
  ⟨833, 1, 10, 8, 38⟩,
  ⟨833, 64, 10, 10, 40⟩,
  ⟨833, 65, 10, 10, 60⟩,
  ⟨833, 256, 10, 10, 40⟩,
  ⟨833, 257, 10, 10, 60⟩,
  ⟨833, 320, 8, 10, 58⟩,
  ⟨833, 321, 8, 10, 60⟩,
  ⟨833, 512, 10, 10, 40⟩,
  ⟨833, 513, 10, 10, 60⟩,
  ⟨833, 576, 8, 10, 58⟩,
  ⟨833, 577, 8, 10, 60⟩,
  ⟨833, 768, 8, 10, 58⟩,
  ⟨833, 769, 8, 10, 60⟩,
  ⟨833, 832, 6, 10, 52⟩,
  ⟨833, 833, 0, 10, 40⟩,
  ⟨834, 2, 10, 8, 38⟩,
  ⟨834, 64, 10, 10, 40⟩,
  ⟨834, 66, 10, 10, 60⟩,
  ⟨834, 256, 10, 10, 40⟩,
  ⟨834, 258, 10, 10, 60⟩,
  ⟨834, 320, 8, 10, 58⟩,
  ⟨834, 322, 8, 10, 60⟩,
  ⟨834, 512, 10, 10, 40⟩,
  ⟨834, 514, 10, 10, 60⟩,
  ⟨834, 576, 8, 10, 58⟩,
  ⟨834, 578, 8, 10, 60⟩,
  ⟨834, 768, 8, 10, 58⟩,
  ⟨834, 770, 8, 10, 60⟩,
  ⟨834, 832, 6, 10, 52⟩,
  ⟨834, 834, 0, 10, 40⟩,
  ⟨835, 1, 8, 8, 46⟩,
  ⟨835, 2, 8, 8, 46⟩,
  ⟨835, 64, 8, 8, 46⟩,
  ⟨835, 65, 8, 10, 72⟩,
  ⟨835, 66, 8, 10, 72⟩,
  ⟨835, 256, 8, 8, 46⟩,
  ⟨835, 257, 8, 10, 72⟩,
  ⟨835, 258, 8, 10, 72⟩,
  ⟨835, 320, 8, 10, 70⟩,
  ⟨835, 321, 8, 10, 80⟩,
  ⟨835, 322, 8, 10, 80⟩,
  ⟨835, 512, 8, 8, 46⟩,
  ⟨835, 513, 8, 10, 72⟩,
  ⟨835, 514, 8, 10, 72⟩,
  ⟨835, 576, 8, 10, 70⟩,
  ⟨835, 577, 8, 10, 80⟩,
  ⟨835, 578, 8, 10, 80⟩,
  ⟨835, 768, 8, 10, 70⟩,
  ⟨835, 769, 8, 10, 80⟩,
  ⟨835, 770, 8, 10, 80⟩,
  ⟨835, 832, 6, 10, 74⟩,
  ⟨835, 833, 6, 10, 68⟩,
  ⟨835, 834, 6, 10, 68⟩,
  ⟨836, 4, 10, 8, 38⟩,
  ⟨836, 64, 10, 10, 40⟩,
  ⟨836, 68, 10, 10, 60⟩,
  ⟨836, 256, 10, 10, 40⟩,
  ⟨836, 260, 10, 10, 60⟩,
  ⟨836, 320, 8, 10, 58⟩,
  ⟨836, 324, 8, 10, 60⟩,
  ⟨836, 512, 10, 10, 40⟩,
  ⟨836, 516, 10, 10, 60⟩,
  ⟨836, 576, 8, 10, 58⟩,
  ⟨836, 580, 8, 10, 60⟩,
  ⟨836, 768, 8, 10, 58⟩,
  ⟨836, 772, 8, 10, 60⟩,
  ⟨836, 832, 6, 10, 52⟩,
  ⟨836, 836, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range832Keys : erdos1011PriceS10A5L5Range832Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range832Domain 832 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range832Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range832Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range832 {R J : Nat}
    (hR : 832 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range832Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range832Keys erdos1011PriceS10A5L5Range832Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range832
