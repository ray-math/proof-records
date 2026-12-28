import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange627Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange627Table : List Erdos1011PriceWitness := [
  ⟨627, 1, 8, 8, 48⟩,
  ⟨627, 2, 8, 6, 48⟩,
  ⟨627, 16, 8, 6, 48⟩,
  ⟨627, 18, 6, 8, 80⟩,
  ⟨627, 32, 8, 8, 48⟩,
  ⟨627, 33, 6, 8, 80⟩,
  ⟨627, 34, 6, 8, 80⟩,
  ⟨627, 48, 6, 8, 80⟩,
  ⟨627, 50, 6, 8, 96⟩,
  ⟨627, 64, 8, 8, 48⟩,
  ⟨627, 65, 6, 8, 80⟩,
  ⟨627, 66, 6, 8, 80⟩,
  ⟨627, 80, 6, 8, 80⟩,
  ⟨627, 82, 6, 8, 96⟩,
  ⟨627, 96, 6, 8, 80⟩,
  ⟨627, 97, 6, 10, 96⟩,
  ⟨627, 98, 6, 10, 96⟩,
  ⟨627, 112, 6, 10, 96⟩,
  ⟨627, 114, 6, 10, 102⟩,
  ⟨627, 512, 8, 8, 48⟩,
  ⟨627, 513, 6, 8, 80⟩,
  ⟨627, 514, 6, 8, 80⟩,
  ⟨627, 528, 6, 8, 80⟩,
  ⟨627, 530, 6, 8, 96⟩,
  ⟨627, 544, 6, 8, 80⟩,
  ⟨627, 545, 6, 10, 96⟩,
  ⟨627, 546, 6, 10, 96⟩,
  ⟨627, 560, 6, 10, 96⟩,
  ⟨627, 562, 6, 10, 102⟩,
  ⟨627, 576, 6, 8, 80⟩,
  ⟨627, 577, 6, 10, 96⟩,
  ⟨627, 578, 6, 10, 96⟩,
  ⟨627, 592, 6, 10, 96⟩,
  ⟨627, 594, 6, 10, 102⟩,
  ⟨627, 608, 6, 10, 96⟩,
  ⟨627, 609, 4, 12, 104⟩,
  ⟨627, 610, 6, 12, 104⟩,
  ⟨627, 624, 6, 12, 104⟩,
  ⟨627, 626, 6, 12, 100⟩,
  ⟨628, 4, 10, 6, 48⟩,
  ⟨628, 16, 10, 6, 48⟩,
  ⟨628, 20, 8, 8, 76⟩,
  ⟨628, 32, 8, 10, 50⟩,
  ⟨628, 36, 8, 10, 76⟩,
  ⟨628, 48, 8, 10, 76⟩,
  ⟨628, 52, 8, 10, 86⟩,
  ⟨628, 64, 8, 10, 50⟩,
  ⟨628, 68, 8, 10, 76⟩,
  ⟨628, 80, 8, 10, 76⟩,
  ⟨628, 84, 8, 10, 86⟩,
  ⟨628, 96, 8, 10, 76⟩,
  ⟨628, 100, 8, 10, 88⟩,
  ⟨628, 112, 8, 10, 88⟩,
  ⟨628, 116, 8, 12, 84⟩,
  ⟨628, 512, 8, 10, 50⟩,
  ⟨628, 516, 8, 10, 76⟩,
  ⟨628, 528, 8, 10, 76⟩,
  ⟨628, 532, 8, 10, 86⟩,
  ⟨628, 544, 8, 10, 76⟩,
  ⟨628, 548, 8, 10, 88⟩,
  ⟨628, 560, 8, 10, 88⟩,
  ⟨628, 564, 8, 12, 84⟩,
  ⟨628, 576, 8, 10, 76⟩,
  ⟨628, 580, 8, 10, 88⟩,
  ⟨628, 592, 8, 10, 88⟩,
  ⟨628, 596, 8, 12, 84⟩,
  ⟨628, 608, 6, 12, 80⟩,
  ⟨628, 612, 4, 12, 80⟩,
  ⟨628, 624, 4, 12, 80⟩,
  ⟨628, 628, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange627Keys : erdos1011PriceS10A7L5EdgeRange627Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange627Domain 627 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange627Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange627Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange627 {R J : Nat}
    (hR : 627 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange627Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange627Keys erdos1011PriceS10A7L5EdgeRange627Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange627
