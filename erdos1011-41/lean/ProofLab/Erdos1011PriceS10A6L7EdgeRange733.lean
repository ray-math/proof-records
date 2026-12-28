import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange733Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange733Table : List Erdos1011PriceWitness := [
  ⟨733, 1, 6, 4, 48⟩,
  ⟨733, 4, 6, 4, 48⟩,
  ⟨733, 5, 6, 6, 80⟩,
  ⟨733, 8, 6, 6, 48⟩,
  ⟨733, 9, 6, 6, 80⟩,
  ⟨733, 16, 6, 4, 48⟩,
  ⟨733, 17, 6, 6, 78⟩,
  ⟨733, 20, 6, 6, 78⟩,
  ⟨733, 21, 6, 6, 100⟩,
  ⟨733, 64, 6, 4, 48⟩,
  ⟨733, 68, 6, 6, 78⟩,
  ⟨733, 72, 6, 6, 80⟩,
  ⟨733, 80, 6, 6, 80⟩,
  ⟨733, 84, 6, 6, 100⟩,
  ⟨733, 128, 6, 6, 48⟩,
  ⟨733, 129, 6, 6, 80⟩,
  ⟨733, 132, 6, 6, 80⟩,
  ⟨733, 133, 4, 8, 100⟩,
  ⟨733, 136, 4, 8, 76⟩,
  ⟨733, 137, 4, 8, 92⟩,
  ⟨733, 144, 6, 6, 80⟩,
  ⟨733, 145, 4, 8, 98⟩,
  ⟨733, 148, 4, 8, 98⟩,
  ⟨733, 149, 4, 8, 108⟩,
  ⟨733, 192, 6, 6, 80⟩,
  ⟨733, 196, 4, 8, 98⟩,
  ⟨733, 200, 4, 8, 92⟩,
  ⟨733, 208, 4, 8, 100⟩,
  ⟨733, 212, 4, 8, 108⟩,
  ⟨733, 512, 6, 6, 48⟩,
  ⟨733, 513, 6, 6, 80⟩,
  ⟨733, 516, 6, 6, 80⟩,
  ⟨733, 517, 4, 8, 100⟩,
  ⟨733, 520, 4, 8, 76⟩,
  ⟨733, 521, 4, 8, 92⟩,
  ⟨733, 528, 6, 6, 80⟩,
  ⟨733, 529, 4, 8, 98⟩,
  ⟨733, 532, 4, 8, 98⟩,
  ⟨733, 533, 4, 8, 108⟩,
  ⟨733, 576, 6, 6, 80⟩,
  ⟨733, 580, 4, 8, 98⟩,
  ⟨733, 584, 4, 8, 92⟩,
  ⟨733, 592, 4, 8, 100⟩,
  ⟨733, 596, 4, 8, 108⟩,
  ⟨733, 640, 4, 8, 76⟩,
  ⟨733, 641, 4, 8, 92⟩,
  ⟨733, 644, 4, 8, 92⟩,
  ⟨733, 645, 4, 10, 104⟩,
  ⟨733, 648, 4, 10, 88⟩,
  ⟨733, 649, 3, 10, 97⟩,
  ⟨733, 656, 4, 8, 92⟩,
  ⟨733, 657, 4, 8, 102⟩,
  ⟨733, 660, 4, 8, 102⟩,
  ⟨733, 661, 4, 10, 106⟩,
  ⟨733, 704, 4, 8, 92⟩,
  ⟨733, 708, 4, 8, 102⟩,
  ⟨733, 712, 3, 10, 97⟩,
  ⟨733, 720, 4, 10, 104⟩,
  ⟨733, 724, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange733Keys : erdos1011PriceS10A6L7EdgeRange733Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange733Domain 733 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange733Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange733Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange733 {R J : Nat}
    (hR : 733 ≤ R ∧ R < 734) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange733Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange733Keys erdos1011PriceS10A6L7EdgeRange733Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange733
