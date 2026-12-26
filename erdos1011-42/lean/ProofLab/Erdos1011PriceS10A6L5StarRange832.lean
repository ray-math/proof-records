import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange832Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange832Table : List Erdos1011PriceWitness := [
  ⟨832, 64, 10, 10, 30⟩,
  ⟨832, 256, 10, 10, 30⟩,
  ⟨832, 320, 10, 12, 44⟩,
  ⟨832, 512, 10, 10, 30⟩,
  ⟨832, 576, 10, 12, 44⟩,
  ⟨832, 768, 10, 12, 44⟩,
  ⟨832, 832, 0, 12, 36⟩,
  ⟨833, 1, 10, 8, 38⟩,
  ⟨833, 64, 10, 10, 40⟩,
  ⟨833, 65, 10, 10, 60⟩,
  ⟨833, 256, 10, 10, 40⟩,
  ⟨833, 257, 10, 10, 60⟩,
  ⟨833, 320, 8, 12, 62⟩,
  ⟨833, 321, 8, 12, 66⟩,
  ⟨833, 512, 10, 10, 40⟩,
  ⟨833, 513, 10, 10, 60⟩,
  ⟨833, 576, 8, 12, 62⟩,
  ⟨833, 577, 8, 12, 66⟩,
  ⟨833, 768, 8, 12, 62⟩,
  ⟨833, 769, 8, 12, 66⟩,
  ⟨833, 832, 6, 12, 58⟩,
  ⟨833, 833, 0, 12, 48⟩,
  ⟨834, 2, 10, 8, 38⟩,
  ⟨834, 64, 10, 10, 40⟩,
  ⟨834, 66, 10, 10, 60⟩,
  ⟨834, 256, 10, 10, 40⟩,
  ⟨834, 258, 10, 10, 60⟩,
  ⟨834, 320, 8, 12, 62⟩,
  ⟨834, 322, 8, 12, 66⟩,
  ⟨834, 512, 10, 10, 40⟩,
  ⟨834, 514, 10, 10, 60⟩,
  ⟨834, 576, 8, 12, 62⟩,
  ⟨834, 578, 8, 12, 66⟩,
  ⟨834, 768, 8, 12, 62⟩,
  ⟨834, 770, 8, 12, 66⟩,
  ⟨834, 832, 6, 12, 58⟩,
  ⟨834, 834, 0, 12, 48⟩,
  ⟨835, 1, 8, 8, 46⟩,
  ⟨835, 2, 8, 8, 46⟩,
  ⟨835, 64, 8, 8, 46⟩,
  ⟨835, 65, 8, 10, 72⟩,
  ⟨835, 66, 8, 10, 72⟩,
  ⟨835, 256, 8, 8, 46⟩,
  ⟨835, 257, 8, 10, 72⟩,
  ⟨835, 258, 8, 10, 72⟩,
  ⟨835, 320, 8, 10, 72⟩,
  ⟨835, 321, 8, 10, 86⟩,
  ⟨835, 322, 8, 10, 86⟩,
  ⟨835, 512, 8, 8, 46⟩,
  ⟨835, 513, 8, 10, 72⟩,
  ⟨835, 514, 8, 10, 72⟩,
  ⟨835, 576, 8, 10, 72⟩,
  ⟨835, 577, 8, 10, 86⟩,
  ⟨835, 578, 8, 10, 86⟩,
  ⟨835, 768, 8, 10, 72⟩,
  ⟨835, 769, 8, 10, 86⟩,
  ⟨835, 770, 8, 10, 86⟩,
  ⟨835, 832, 6, 12, 80⟩,
  ⟨835, 833, 6, 12, 76⟩,
  ⟨835, 834, 6, 12, 76⟩,
  ⟨836, 4, 10, 8, 38⟩,
  ⟨836, 64, 10, 10, 40⟩,
  ⟨836, 68, 10, 10, 60⟩,
  ⟨836, 256, 10, 10, 40⟩,
  ⟨836, 260, 10, 10, 60⟩,
  ⟨836, 320, 8, 12, 62⟩,
  ⟨836, 324, 8, 12, 66⟩,
  ⟨836, 512, 10, 10, 40⟩,
  ⟨836, 516, 10, 10, 60⟩,
  ⟨836, 576, 8, 12, 62⟩,
  ⟨836, 580, 8, 12, 66⟩,
  ⟨836, 768, 8, 12, 62⟩,
  ⟨836, 772, 8, 12, 66⟩,
  ⟨836, 832, 6, 12, 58⟩,
  ⟨836, 836, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange832Keys : erdos1011PriceS10A6L5StarRange832Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange832Domain 832 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange832Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange832Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange832 {R J : Nat}
    (hR : 832 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange832Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange832Keys erdos1011PriceS10A6L5StarRange832Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange832
