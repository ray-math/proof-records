import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange711Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange711Table : List Erdos1011PriceWitness := [
  ⟨711, 1, 8, 6, 48⟩,
  ⟨711, 2, 8, 8, 48⟩,
  ⟨711, 4, 8, 6, 48⟩,
  ⟨711, 5, 6, 8, 80⟩,
  ⟨711, 64, 8, 8, 48⟩,
  ⟨711, 65, 6, 8, 80⟩,
  ⟨711, 66, 6, 8, 80⟩,
  ⟨711, 68, 6, 8, 80⟩,
  ⟨711, 69, 6, 8, 96⟩,
  ⟨711, 128, 8, 8, 48⟩,
  ⟨711, 129, 6, 8, 80⟩,
  ⟨711, 130, 6, 8, 80⟩,
  ⟨711, 132, 6, 8, 80⟩,
  ⟨711, 133, 6, 8, 96⟩,
  ⟨711, 192, 6, 8, 80⟩,
  ⟨711, 193, 6, 10, 96⟩,
  ⟨711, 194, 6, 10, 96⟩,
  ⟨711, 196, 6, 10, 96⟩,
  ⟨711, 197, 6, 10, 102⟩,
  ⟨711, 512, 8, 8, 48⟩,
  ⟨711, 513, 6, 8, 80⟩,
  ⟨711, 514, 6, 8, 80⟩,
  ⟨711, 516, 6, 8, 80⟩,
  ⟨711, 517, 6, 8, 96⟩,
  ⟨711, 576, 6, 8, 80⟩,
  ⟨711, 577, 6, 10, 96⟩,
  ⟨711, 578, 6, 10, 96⟩,
  ⟨711, 580, 6, 10, 96⟩,
  ⟨711, 581, 6, 10, 102⟩,
  ⟨711, 640, 6, 8, 80⟩,
  ⟨711, 641, 6, 10, 96⟩,
  ⟨711, 642, 6, 10, 96⟩,
  ⟨711, 644, 6, 10, 96⟩,
  ⟨711, 645, 6, 10, 102⟩,
  ⟨711, 704, 6, 10, 96⟩,
  ⟨711, 705, 6, 12, 104⟩,
  ⟨711, 706, 4, 12, 104⟩,
  ⟨711, 708, 6, 12, 104⟩,
  ⟨711, 709, 6, 12, 100⟩,
  ⟨712, 8, 10, 8, 38⟩,
  ⟨712, 64, 10, 10, 40⟩,
  ⟨712, 72, 10, 10, 60⟩,
  ⟨712, 128, 10, 10, 40⟩,
  ⟨712, 136, 10, 10, 60⟩,
  ⟨712, 192, 8, 12, 62⟩,
  ⟨712, 200, 8, 12, 66⟩,
  ⟨712, 512, 10, 10, 40⟩,
  ⟨712, 520, 10, 10, 60⟩,
  ⟨712, 576, 8, 12, 62⟩,
  ⟨712, 584, 8, 12, 66⟩,
  ⟨712, 640, 8, 12, 62⟩,
  ⟨712, 648, 8, 12, 66⟩,
  ⟨712, 704, 6, 12, 64⟩,
  ⟨712, 712, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange711Keys : erdos1011PriceS10A7L5EdgeRange711Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange711Domain 711 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange711Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange711Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange711 {R J : Nat}
    (hR : 711 ≤ R ∧ R < 713) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange711Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange711Keys erdos1011PriceS10A7L5EdgeRange711Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange711
