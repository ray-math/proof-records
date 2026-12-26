import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange718Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange718Table : List Erdos1011PriceWitness := [
  ⟨718, 2, 8, 6, 48⟩,
  ⟨718, 4, 8, 8, 48⟩,
  ⟨718, 8, 8, 6, 48⟩,
  ⟨718, 10, 6, 8, 80⟩,
  ⟨718, 64, 8, 8, 48⟩,
  ⟨718, 66, 6, 8, 80⟩,
  ⟨718, 68, 6, 8, 80⟩,
  ⟨718, 72, 6, 8, 80⟩,
  ⟨718, 74, 6, 8, 96⟩,
  ⟨718, 128, 8, 8, 48⟩,
  ⟨718, 130, 6, 8, 80⟩,
  ⟨718, 132, 6, 8, 80⟩,
  ⟨718, 136, 6, 8, 80⟩,
  ⟨718, 138, 6, 8, 96⟩,
  ⟨718, 192, 6, 8, 80⟩,
  ⟨718, 194, 6, 10, 96⟩,
  ⟨718, 196, 6, 10, 96⟩,
  ⟨718, 200, 6, 10, 96⟩,
  ⟨718, 202, 6, 10, 102⟩,
  ⟨718, 512, 8, 8, 48⟩,
  ⟨718, 514, 6, 8, 80⟩,
  ⟨718, 516, 6, 8, 80⟩,
  ⟨718, 520, 6, 8, 80⟩,
  ⟨718, 522, 6, 8, 96⟩,
  ⟨718, 576, 6, 8, 80⟩,
  ⟨718, 578, 6, 10, 96⟩,
  ⟨718, 580, 6, 10, 96⟩,
  ⟨718, 584, 6, 10, 96⟩,
  ⟨718, 586, 6, 10, 102⟩,
  ⟨718, 640, 6, 8, 80⟩,
  ⟨718, 642, 6, 10, 96⟩,
  ⟨718, 644, 6, 10, 96⟩,
  ⟨718, 648, 6, 10, 96⟩,
  ⟨718, 650, 6, 10, 102⟩,
  ⟨718, 704, 6, 10, 96⟩,
  ⟨718, 706, 6, 12, 104⟩,
  ⟨718, 708, 4, 12, 104⟩,
  ⟨718, 712, 6, 12, 104⟩,
  ⟨718, 714, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange718Keys : erdos1011PriceS10A7L5EdgeRange718Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange718Domain 718 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange718Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange718Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange718 {R J : Nat}
    (hR : 718 ≤ R ∧ R < 719) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange718Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange718Keys erdos1011PriceS10A7L5EdgeRange718Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange718
