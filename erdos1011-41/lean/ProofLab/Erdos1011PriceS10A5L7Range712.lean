import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range712Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range712Table : List Erdos1011PriceWitness := [
  ⟨712, 8, 10, 8, 38⟩,
  ⟨712, 64, 10, 8, 38⟩,
  ⟨712, 72, 8, 8, 56⟩,
  ⟨712, 128, 8, 10, 38⟩,
  ⟨712, 136, 8, 10, 56⟩,
  ⟨712, 192, 8, 10, 56⟩,
  ⟨712, 200, 8, 10, 58⟩,
  ⟨712, 512, 8, 10, 38⟩,
  ⟨712, 520, 8, 10, 56⟩,
  ⟨712, 576, 8, 10, 56⟩,
  ⟨712, 584, 8, 10, 58⟩,
  ⟨712, 640, 6, 10, 52⟩,
  ⟨712, 648, 6, 10, 52⟩,
  ⟨712, 704, 6, 10, 52⟩,
  ⟨712, 712, 0, 10, 40⟩,
  ⟨713, 1, 8, 8, 40⟩,
  ⟨713, 8, 8, 6, 40⟩,
  ⟨713, 9, 8, 8, 64⟩,
  ⟨713, 64, 8, 8, 40⟩,
  ⟨713, 72, 8, 8, 64⟩,
  ⟨713, 128, 8, 8, 40⟩,
  ⟨713, 129, 8, 8, 68⟩,
  ⟨713, 136, 8, 8, 66⟩,
  ⟨713, 137, 6, 10, 78⟩,
  ⟨713, 192, 8, 8, 68⟩,
  ⟨713, 200, 6, 10, 78⟩,
  ⟨713, 512, 8, 8, 40⟩,
  ⟨713, 513, 8, 8, 68⟩,
  ⟨713, 520, 8, 8, 66⟩,
  ⟨713, 521, 6, 10, 78⟩,
  ⟨713, 576, 8, 8, 68⟩,
  ⟨713, 584, 6, 10, 78⟩,
  ⟨713, 640, 6, 10, 66⟩,
  ⟨713, 641, 6, 10, 72⟩,
  ⟨713, 648, 6, 10, 74⟩,
  ⟨713, 649, 6, 10, 68⟩,
  ⟨713, 704, 6, 10, 72⟩,
  ⟨713, 712, 6, 10, 68⟩,
  ⟨714, 2, 8, 6, 46⟩,
  ⟨714, 8, 8, 6, 48⟩,
  ⟨714, 10, 8, 6, 72⟩,
  ⟨714, 64, 8, 6, 48⟩,
  ⟨714, 66, 8, 6, 72⟩,
  ⟨714, 72, 8, 6, 72⟩,
  ⟨714, 74, 8, 8, 80⟩,
  ⟨714, 128, 8, 10, 46⟩,
  ⟨714, 130, 8, 8, 72⟩,
  ⟨714, 136, 8, 10, 72⟩,
  ⟨714, 138, 8, 10, 82⟩,
  ⟨714, 192, 8, 10, 72⟩,
  ⟨714, 194, 8, 10, 82⟩,
  ⟨714, 200, 8, 10, 82⟩,
  ⟨714, 202, 8, 10, 76⟩,
  ⟨714, 512, 8, 10, 46⟩,
  ⟨714, 514, 8, 8, 72⟩,
  ⟨714, 520, 8, 10, 72⟩,
  ⟨714, 522, 8, 10, 82⟩,
  ⟨714, 576, 8, 10, 72⟩,
  ⟨714, 578, 8, 10, 82⟩,
  ⟨714, 584, 8, 10, 82⟩,
  ⟨714, 586, 8, 10, 76⟩,
  ⟨714, 640, 6, 10, 60⟩,
  ⟨714, 642, 6, 10, 70⟩,
  ⟨714, 648, 4, 10, 68⟩,
  ⟨714, 650, 4, 10, 66⟩,
  ⟨714, 704, 4, 10, 68⟩,
  ⟨714, 706, 4, 10, 66⟩,
  ⟨714, 712, 4, 10, 60⟩,
  ⟨714, 714, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L7Range712Keys : erdos1011PriceS10A5L7Range712Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range712Domain 712 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range712Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range712Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range712 {R J : Nat}
    (hR : 712 ≤ R ∧ R < 715) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range712Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range712Keys erdos1011PriceS10A5L7Range712Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range712
