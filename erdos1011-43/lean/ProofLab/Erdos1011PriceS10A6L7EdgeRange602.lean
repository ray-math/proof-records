import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange602Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange602Table : List Erdos1011PriceWitness := [
  ⟨602, 2, 10, 6, 50⟩,
  ⟨602, 8, 10, 8, 52⟩,
  ⟨602, 10, 10, 8, 82⟩,
  ⟨602, 16, 10, 8, 52⟩,
  ⟨602, 18, 10, 8, 80⟩,
  ⟨602, 64, 10, 6, 50⟩,
  ⟨602, 66, 10, 8, 78⟩,
  ⟨602, 72, 10, 8, 80⟩,
  ⟨602, 74, 10, 8, 92⟩,
  ⟨602, 80, 10, 8, 82⟩,
  ⟨602, 82, 10, 8, 92⟩,
  ⟨602, 512, 8, 10, 48⟩,
  ⟨602, 514, 8, 10, 74⟩,
  ⟨602, 520, 8, 10, 74⟩,
  ⟨602, 522, 6, 10, 86⟩,
  ⟨602, 528, 8, 10, 74⟩,
  ⟨602, 530, 6, 10, 84⟩,
  ⟨602, 576, 8, 10, 74⟩,
  ⟨602, 578, 8, 10, 84⟩,
  ⟨602, 584, 6, 10, 84⟩,
  ⟨602, 586, 8, 10, 82⟩,
  ⟨602, 592, 6, 10, 86⟩,
  ⟨602, 594, 8, 10, 82⟩,
  ⟨603, 1, 8, 8, 52⟩,
  ⟨603, 2, 8, 6, 52⟩,
  ⟨603, 8, 8, 6, 52⟩,
  ⟨603, 9, 6, 8, 86⟩,
  ⟨603, 10, 8, 8, 86⟩,
  ⟨603, 16, 8, 6, 52⟩,
  ⟨603, 17, 6, 8, 86⟩,
  ⟨603, 18, 8, 8, 84⟩,
  ⟨603, 64, 8, 6, 52⟩,
  ⟨603, 66, 8, 8, 84⟩,
  ⟨603, 72, 8, 8, 84⟩,
  ⟨603, 74, 8, 8, 104⟩,
  ⟨603, 80, 8, 8, 86⟩,
  ⟨603, 82, 8, 8, 104⟩,
  ⟨603, 512, 8, 8, 52⟩,
  ⟨603, 513, 6, 10, 78⟩,
  ⟨603, 514, 6, 8, 86⟩,
  ⟨603, 520, 6, 8, 86⟩,
  ⟨603, 521, 6, 10, 94⟩,
  ⟨603, 522, 6, 10, 102⟩,
  ⟨603, 528, 6, 8, 86⟩,
  ⟨603, 529, 6, 10, 94⟩,
  ⟨603, 530, 6, 10, 100⟩,
  ⟨603, 576, 6, 8, 86⟩,
  ⟨603, 578, 6, 10, 100⟩,
  ⟨603, 584, 6, 10, 100⟩,
  ⟨603, 586, 6, 10, 106⟩,
  ⟨603, 592, 6, 10, 102⟩,
  ⟨603, 594, 6, 10, 106⟩,
  ⟨604, 4, 8, 8, 50⟩,
  ⟨604, 8, 8, 10, 48⟩,
  ⟨604, 16, 10, 8, 48⟩,
  ⟨604, 20, 8, 8, 76⟩,
  ⟨604, 64, 10, 6, 48⟩,
  ⟨604, 68, 8, 8, 74⟩,
  ⟨604, 72, 8, 10, 74⟩,
  ⟨604, 80, 8, 8, 76⟩,
  ⟨604, 84, 8, 10, 86⟩,
  ⟨604, 512, 8, 10, 48⟩,
  ⟨604, 516, 8, 10, 74⟩,
  ⟨604, 520, 8, 10, 74⟩,
  ⟨604, 528, 8, 10, 74⟩,
  ⟨604, 532, 8, 10, 86⟩,
  ⟨604, 576, 8, 10, 74⟩,
  ⟨604, 580, 8, 10, 84⟩,
  ⟨604, 584, 8, 10, 86⟩,
  ⟨604, 592, 8, 10, 86⟩,
  ⟨604, 596, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange602Keys : erdos1011PriceS10A6L7EdgeRange602Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange602Domain 602 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange602Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange602Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange602 {R J : Nat}
    (hR : 602 ≤ R ∧ R < 605) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange602Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange602Keys erdos1011PriceS10A6L7EdgeRange602Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange602
