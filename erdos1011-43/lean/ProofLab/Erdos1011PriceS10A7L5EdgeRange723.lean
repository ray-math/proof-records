import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange723Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange723Table : List Erdos1011PriceWitness := [
  ⟨723, 1, 8, 8, 48⟩,
  ⟨723, 2, 8, 6, 48⟩,
  ⟨723, 16, 8, 6, 48⟩,
  ⟨723, 18, 6, 8, 80⟩,
  ⟨723, 64, 8, 8, 48⟩,
  ⟨723, 65, 6, 8, 80⟩,
  ⟨723, 66, 6, 8, 80⟩,
  ⟨723, 80, 6, 8, 80⟩,
  ⟨723, 82, 6, 8, 96⟩,
  ⟨723, 128, 8, 8, 48⟩,
  ⟨723, 129, 6, 8, 80⟩,
  ⟨723, 130, 6, 8, 80⟩,
  ⟨723, 144, 6, 8, 80⟩,
  ⟨723, 146, 6, 8, 96⟩,
  ⟨723, 192, 6, 8, 80⟩,
  ⟨723, 193, 6, 10, 96⟩,
  ⟨723, 194, 6, 10, 96⟩,
  ⟨723, 208, 6, 10, 96⟩,
  ⟨723, 210, 6, 10, 102⟩,
  ⟨723, 512, 8, 8, 48⟩,
  ⟨723, 513, 6, 8, 80⟩,
  ⟨723, 514, 6, 8, 80⟩,
  ⟨723, 528, 6, 8, 80⟩,
  ⟨723, 530, 6, 8, 96⟩,
  ⟨723, 576, 6, 8, 80⟩,
  ⟨723, 577, 6, 10, 96⟩,
  ⟨723, 578, 6, 10, 96⟩,
  ⟨723, 592, 6, 10, 96⟩,
  ⟨723, 594, 6, 10, 102⟩,
  ⟨723, 640, 6, 8, 80⟩,
  ⟨723, 641, 6, 10, 96⟩,
  ⟨723, 642, 6, 10, 96⟩,
  ⟨723, 656, 6, 10, 96⟩,
  ⟨723, 658, 6, 10, 102⟩,
  ⟨723, 704, 6, 10, 96⟩,
  ⟨723, 705, 4, 12, 104⟩,
  ⟨723, 706, 6, 12, 104⟩,
  ⟨723, 720, 6, 12, 104⟩,
  ⟨723, 722, 6, 12, 100⟩,
  ⟨724, 4, 10, 6, 48⟩,
  ⟨724, 16, 10, 6, 48⟩,
  ⟨724, 20, 8, 8, 76⟩,
  ⟨724, 64, 8, 10, 50⟩,
  ⟨724, 68, 8, 10, 76⟩,
  ⟨724, 80, 8, 10, 76⟩,
  ⟨724, 84, 8, 10, 86⟩,
  ⟨724, 128, 8, 10, 50⟩,
  ⟨724, 132, 8, 10, 76⟩,
  ⟨724, 144, 8, 10, 76⟩,
  ⟨724, 148, 8, 10, 86⟩,
  ⟨724, 192, 8, 10, 76⟩,
  ⟨724, 196, 8, 10, 88⟩,
  ⟨724, 208, 8, 10, 88⟩,
  ⟨724, 212, 8, 12, 84⟩,
  ⟨724, 512, 8, 10, 50⟩,
  ⟨724, 516, 8, 10, 76⟩,
  ⟨724, 528, 8, 10, 76⟩,
  ⟨724, 532, 8, 10, 86⟩,
  ⟨724, 576, 8, 10, 76⟩,
  ⟨724, 580, 8, 10, 88⟩,
  ⟨724, 592, 8, 10, 88⟩,
  ⟨724, 596, 8, 12, 84⟩,
  ⟨724, 640, 8, 10, 76⟩,
  ⟨724, 644, 8, 10, 88⟩,
  ⟨724, 656, 8, 10, 88⟩,
  ⟨724, 660, 8, 12, 84⟩,
  ⟨724, 704, 6, 12, 80⟩,
  ⟨724, 708, 4, 12, 80⟩,
  ⟨724, 720, 4, 12, 80⟩,
  ⟨724, 724, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange723Keys : erdos1011PriceS10A7L5EdgeRange723Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange723Domain 723 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange723Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange723Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange723 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange723Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange723Keys erdos1011PriceS10A7L5EdgeRange723Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange723
