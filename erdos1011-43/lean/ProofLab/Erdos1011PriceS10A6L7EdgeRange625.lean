import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange625Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange625Table : List Erdos1011PriceWitness := [
  ⟨625, 1, 8, 8, 46⟩,
  ⟨625, 16, 8, 8, 46⟩,
  ⟨625, 17, 8, 8, 72⟩,
  ⟨625, 32, 8, 8, 46⟩,
  ⟨625, 33, 8, 10, 72⟩,
  ⟨625, 64, 8, 8, 46⟩,
  ⟨625, 80, 8, 10, 72⟩,
  ⟨625, 512, 8, 8, 46⟩,
  ⟨625, 513, 8, 10, 72⟩,
  ⟨625, 528, 8, 10, 72⟩,
  ⟨625, 529, 8, 10, 84⟩,
  ⟨625, 544, 8, 10, 72⟩,
  ⟨625, 545, 8, 10, 86⟩,
  ⟨625, 576, 8, 10, 72⟩,
  ⟨625, 592, 8, 10, 86⟩,
  ⟨626, 2, 10, 6, 48⟩,
  ⟨626, 16, 8, 8, 50⟩,
  ⟨626, 18, 8, 8, 74⟩,
  ⟨626, 32, 8, 10, 48⟩,
  ⟨626, 34, 8, 10, 74⟩,
  ⟨626, 64, 10, 8, 48⟩,
  ⟨626, 66, 8, 8, 76⟩,
  ⟨626, 80, 8, 8, 76⟩,
  ⟨626, 82, 8, 10, 86⟩,
  ⟨626, 512, 8, 10, 48⟩,
  ⟨626, 514, 8, 10, 74⟩,
  ⟨626, 528, 8, 10, 74⟩,
  ⟨626, 530, 8, 10, 84⟩,
  ⟨626, 544, 8, 10, 74⟩,
  ⟨626, 546, 8, 10, 86⟩,
  ⟨626, 576, 8, 10, 74⟩,
  ⟨626, 578, 8, 10, 86⟩,
  ⟨626, 592, 8, 10, 86⟩,
  ⟨626, 594, 8, 10, 84⟩,
  ⟨627, 1, 8, 8, 48⟩,
  ⟨627, 2, 8, 6, 48⟩,
  ⟨627, 16, 8, 6, 48⟩,
  ⟨627, 17, 6, 8, 80⟩,
  ⟨627, 18, 6, 8, 80⟩,
  ⟨627, 32, 8, 8, 48⟩,
  ⟨627, 33, 6, 8, 80⟩,
  ⟨627, 34, 6, 8, 80⟩,
  ⟨627, 64, 8, 8, 48⟩,
  ⟨627, 66, 6, 8, 80⟩,
  ⟨627, 80, 6, 8, 80⟩,
  ⟨627, 82, 6, 8, 96⟩,
  ⟨627, 512, 8, 8, 48⟩,
  ⟨627, 513, 6, 8, 80⟩,
  ⟨627, 514, 6, 8, 80⟩,
  ⟨627, 528, 6, 8, 80⟩,
  ⟨627, 529, 6, 10, 96⟩,
  ⟨627, 530, 6, 8, 96⟩,
  ⟨627, 544, 6, 8, 80⟩,
  ⟨627, 545, 6, 10, 96⟩,
  ⟨627, 546, 6, 10, 96⟩,
  ⟨627, 576, 6, 8, 80⟩,
  ⟨627, 578, 6, 10, 96⟩,
  ⟨627, 592, 6, 10, 96⟩,
  ⟨627, 594, 6, 10, 102⟩,
  ⟨628, 4, 10, 6, 48⟩,
  ⟨628, 16, 10, 8, 48⟩,
  ⟨628, 20, 8, 8, 76⟩,
  ⟨628, 32, 8, 10, 48⟩,
  ⟨628, 36, 8, 10, 74⟩,
  ⟨628, 64, 8, 8, 50⟩,
  ⟨628, 68, 8, 8, 74⟩,
  ⟨628, 80, 8, 8, 76⟩,
  ⟨628, 84, 8, 10, 86⟩,
  ⟨628, 512, 8, 10, 48⟩,
  ⟨628, 516, 8, 10, 74⟩,
  ⟨628, 528, 8, 10, 74⟩,
  ⟨628, 532, 8, 10, 86⟩,
  ⟨628, 544, 8, 10, 74⟩,
  ⟨628, 548, 8, 10, 86⟩,
  ⟨628, 576, 8, 10, 74⟩,
  ⟨628, 580, 8, 10, 84⟩,
  ⟨628, 592, 8, 10, 86⟩,
  ⟨628, 596, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange625Keys : erdos1011PriceS10A6L7EdgeRange625Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange625Domain 625 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange625Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange625Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange625 {R J : Nat}
    (hR : 625 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange625Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange625Keys erdos1011PriceS10A6L7EdgeRange625Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange625
