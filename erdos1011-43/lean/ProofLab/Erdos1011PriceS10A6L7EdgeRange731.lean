import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange731Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange731Table : List Erdos1011PriceWitness := [
  ⟨731, 1, 6, 6, 48⟩,
  ⟨731, 2, 6, 4, 48⟩,
  ⟨731, 8, 6, 4, 48⟩,
  ⟨731, 9, 6, 6, 80⟩,
  ⟨731, 10, 6, 6, 80⟩,
  ⟨731, 16, 6, 4, 48⟩,
  ⟨731, 17, 6, 6, 80⟩,
  ⟨731, 18, 6, 6, 78⟩,
  ⟨731, 64, 6, 4, 48⟩,
  ⟨731, 66, 6, 6, 78⟩,
  ⟨731, 72, 6, 6, 78⟩,
  ⟨731, 74, 6, 6, 100⟩,
  ⟨731, 80, 6, 6, 80⟩,
  ⟨731, 82, 6, 6, 100⟩,
  ⟨731, 128, 6, 6, 48⟩,
  ⟨731, 129, 4, 8, 76⟩,
  ⟨731, 130, 6, 6, 80⟩,
  ⟨731, 136, 6, 6, 80⟩,
  ⟨731, 137, 4, 8, 92⟩,
  ⟨731, 138, 4, 8, 100⟩,
  ⟨731, 144, 6, 6, 80⟩,
  ⟨731, 145, 4, 8, 92⟩,
  ⟨731, 146, 4, 8, 98⟩,
  ⟨731, 192, 6, 6, 80⟩,
  ⟨731, 194, 4, 8, 98⟩,
  ⟨731, 200, 4, 8, 98⟩,
  ⟨731, 202, 4, 8, 108⟩,
  ⟨731, 208, 4, 8, 100⟩,
  ⟨731, 210, 4, 8, 108⟩,
  ⟨731, 512, 6, 6, 48⟩,
  ⟨731, 513, 4, 8, 76⟩,
  ⟨731, 514, 6, 6, 80⟩,
  ⟨731, 520, 6, 6, 80⟩,
  ⟨731, 521, 4, 8, 92⟩,
  ⟨731, 522, 4, 8, 100⟩,
  ⟨731, 528, 6, 6, 80⟩,
  ⟨731, 529, 4, 8, 92⟩,
  ⟨731, 530, 4, 8, 98⟩,
  ⟨731, 576, 6, 6, 80⟩,
  ⟨731, 578, 4, 8, 98⟩,
  ⟨731, 584, 4, 8, 98⟩,
  ⟨731, 586, 4, 8, 108⟩,
  ⟨731, 592, 4, 8, 100⟩,
  ⟨731, 594, 4, 8, 108⟩,
  ⟨731, 640, 4, 8, 76⟩,
  ⟨731, 641, 4, 10, 88⟩,
  ⟨731, 642, 4, 8, 92⟩,
  ⟨731, 648, 4, 8, 92⟩,
  ⟨731, 649, 3, 10, 97⟩,
  ⟨731, 650, 4, 10, 104⟩,
  ⟨731, 656, 4, 8, 92⟩,
  ⟨731, 657, 3, 10, 97⟩,
  ⟨731, 658, 4, 8, 102⟩,
  ⟨731, 704, 4, 8, 92⟩,
  ⟨731, 706, 4, 8, 102⟩,
  ⟨731, 712, 4, 8, 102⟩,
  ⟨731, 714, 4, 10, 106⟩,
  ⟨731, 720, 4, 10, 104⟩,
  ⟨731, 722, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange731Keys : erdos1011PriceS10A6L7EdgeRange731Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange731Domain 731 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange731Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange731Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange731 {R J : Nat}
    (hR : 731 ≤ R ∧ R < 732) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange731Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange731Keys erdos1011PriceS10A6L7EdgeRange731Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange731
