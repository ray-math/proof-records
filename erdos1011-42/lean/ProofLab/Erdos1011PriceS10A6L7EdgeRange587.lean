import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange587Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange587Table : List Erdos1011PriceWitness := [
  ⟨587, 1, 8, 10, 48⟩,
  ⟨587, 2, 10, 8, 48⟩,
  ⟨587, 8, 10, 6, 48⟩,
  ⟨587, 9, 8, 10, 74⟩,
  ⟨587, 10, 8, 8, 76⟩,
  ⟨587, 64, 8, 8, 50⟩,
  ⟨587, 66, 8, 8, 76⟩,
  ⟨587, 72, 8, 8, 74⟩,
  ⟨587, 74, 8, 10, 86⟩,
  ⟨587, 512, 8, 10, 48⟩,
  ⟨587, 513, 8, 10, 74⟩,
  ⟨587, 514, 8, 10, 74⟩,
  ⟨587, 520, 8, 10, 74⟩,
  ⟨587, 521, 8, 10, 86⟩,
  ⟨587, 522, 8, 10, 86⟩,
  ⟨587, 576, 8, 10, 74⟩,
  ⟨587, 578, 8, 10, 86⟩,
  ⟨587, 584, 8, 10, 84⟩,
  ⟨587, 586, 8, 10, 84⟩,
  ⟨588, 4, 10, 10, 40⟩,
  ⟨588, 8, 10, 10, 40⟩,
  ⟨588, 64, 10, 8, 40⟩,
  ⟨588, 68, 10, 10, 60⟩,
  ⟨588, 72, 10, 10, 60⟩,
  ⟨588, 512, 10, 10, 40⟩,
  ⟨588, 516, 8, 10, 62⟩,
  ⟨588, 520, 8, 10, 62⟩,
  ⟨588, 576, 8, 10, 62⟩,
  ⟨588, 580, 8, 12, 64⟩,
  ⟨588, 584, 8, 12, 64⟩,
  ⟨589, 1, 8, 8, 48⟩,
  ⟨589, 4, 8, 8, 48⟩,
  ⟨589, 5, 8, 8, 76⟩,
  ⟨589, 8, 8, 8, 48⟩,
  ⟨589, 9, 8, 8, 74⟩,
  ⟨589, 64, 8, 8, 48⟩,
  ⟨589, 68, 8, 8, 74⟩,
  ⟨589, 72, 8, 10, 72⟩,
  ⟨589, 512, 8, 10, 46⟩,
  ⟨589, 513, 8, 10, 72⟩,
  ⟨589, 516, 8, 10, 72⟩,
  ⟨589, 517, 8, 10, 86⟩,
  ⟨589, 520, 8, 10, 72⟩,
  ⟨589, 521, 8, 10, 84⟩,
  ⟨589, 576, 8, 10, 72⟩,
  ⟨589, 580, 8, 10, 84⟩,
  ⟨589, 584, 6, 10, 80⟩,
  ⟨590, 2, 10, 8, 48⟩,
  ⟨590, 4, 8, 10, 48⟩,
  ⟨590, 8, 8, 8, 50⟩,
  ⟨590, 10, 8, 8, 76⟩,
  ⟨590, 64, 10, 6, 48⟩,
  ⟨590, 66, 8, 8, 76⟩,
  ⟨590, 68, 8, 10, 74⟩,
  ⟨590, 72, 8, 8, 74⟩,
  ⟨590, 74, 8, 10, 86⟩,
  ⟨590, 512, 8, 10, 48⟩,
  ⟨590, 514, 8, 10, 74⟩,
  ⟨590, 516, 8, 10, 74⟩,
  ⟨590, 520, 8, 10, 74⟩,
  ⟨590, 522, 8, 10, 86⟩,
  ⟨590, 576, 8, 10, 74⟩,
  ⟨590, 578, 8, 10, 86⟩,
  ⟨590, 580, 8, 10, 86⟩,
  ⟨590, 584, 8, 10, 84⟩,
  ⟨590, 586, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange587Keys : erdos1011PriceS10A6L7EdgeRange587Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange587Domain 587 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange587Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange587Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange587 {R J : Nat}
    (hR : 587 ≤ R ∧ R < 591) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange587Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange587Keys erdos1011PriceS10A6L7EdgeRange587Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange587
