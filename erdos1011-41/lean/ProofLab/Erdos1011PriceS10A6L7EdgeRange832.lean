import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange832Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange832Table : List Erdos1011PriceWitness := [
  ⟨832, 64, 10, 8, 28⟩,
  ⟨832, 256, 10, 10, 30⟩,
  ⟨832, 320, 10, 10, 40⟩,
  ⟨832, 512, 10, 10, 30⟩,
  ⟨832, 576, 10, 10, 40⟩,
  ⟨832, 768, 8, 12, 40⟩,
  ⟨832, 832, 0, 12, 36⟩,
  ⟨833, 1, 8, 8, 36⟩,
  ⟨833, 64, 8, 8, 36⟩,
  ⟨833, 256, 8, 8, 36⟩,
  ⟨833, 257, 8, 10, 54⟩,
  ⟨833, 320, 8, 10, 54⟩,
  ⟨833, 512, 8, 8, 36⟩,
  ⟨833, 513, 8, 10, 54⟩,
  ⟨833, 576, 8, 10, 54⟩,
  ⟨833, 768, 8, 10, 54⟩,
  ⟨833, 769, 6, 12, 60⟩,
  ⟨833, 832, 6, 12, 60⟩,
  ⟨834, 2, 10, 6, 38⟩,
  ⟨834, 64, 10, 6, 38⟩,
  ⟨834, 66, 10, 8, 56⟩,
  ⟨834, 256, 8, 10, 40⟩,
  ⟨834, 258, 8, 10, 58⟩,
  ⟨834, 320, 8, 10, 58⟩,
  ⟨834, 322, 8, 10, 60⟩,
  ⟨834, 512, 8, 10, 40⟩,
  ⟨834, 514, 8, 10, 58⟩,
  ⟨834, 576, 8, 10, 58⟩,
  ⟨834, 578, 8, 10, 60⟩,
  ⟨834, 768, 6, 12, 52⟩,
  ⟨834, 770, 6, 12, 56⟩,
  ⟨834, 832, 6, 12, 56⟩,
  ⟨834, 834, 0, 12, 48⟩,
  ⟨835, 1, 8, 8, 40⟩,
  ⟨835, 2, 8, 6, 40⟩,
  ⟨835, 64, 8, 6, 40⟩,
  ⟨835, 66, 8, 8, 64⟩,
  ⟨835, 256, 8, 8, 40⟩,
  ⟨835, 257, 6, 10, 66⟩,
  ⟨835, 258, 8, 8, 66⟩,
  ⟨835, 320, 8, 8, 66⟩,
  ⟨835, 322, 6, 10, 78⟩,
  ⟨835, 512, 8, 8, 40⟩,
  ⟨835, 513, 6, 10, 66⟩,
  ⟨835, 514, 8, 8, 66⟩,
  ⟨835, 576, 8, 8, 66⟩,
  ⟨835, 578, 6, 10, 78⟩,
  ⟨835, 768, 6, 10, 66⟩,
  ⟨835, 769, 6, 10, 76⟩,
  ⟨835, 770, 6, 10, 76⟩,
  ⟨835, 832, 6, 10, 76⟩,
  ⟨835, 834, 6, 10, 78⟩,
  ⟨836, 4, 10, 8, 38⟩,
  ⟨836, 64, 10, 8, 38⟩,
  ⟨836, 68, 8, 8, 56⟩,
  ⟨836, 256, 8, 10, 38⟩,
  ⟨836, 260, 8, 10, 56⟩,
  ⟨836, 320, 8, 10, 56⟩,
  ⟨836, 324, 8, 10, 58⟩,
  ⟨836, 512, 8, 10, 38⟩,
  ⟨836, 516, 8, 10, 56⟩,
  ⟨836, 576, 8, 10, 56⟩,
  ⟨836, 580, 8, 10, 58⟩,
  ⟨836, 768, 6, 10, 56⟩,
  ⟨836, 772, 6, 12, 58⟩,
  ⟨836, 832, 6, 12, 58⟩,
  ⟨836, 836, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange832Keys : erdos1011PriceS10A6L7EdgeRange832Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange832Domain 832 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange832Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange832Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange832 {R J : Nat}
    (hR : 832 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange832Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange832Keys erdos1011PriceS10A6L7EdgeRange832Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange832
