import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange723Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange723Table : List Erdos1011PriceWitness := [
  ⟨723, 1, 6, 8, 48⟩,
  ⟨723, 2, 8, 6, 48⟩,
  ⟨723, 16, 8, 4, 46⟩,
  ⟨723, 17, 6, 8, 74⟩,
  ⟨723, 18, 6, 6, 74⟩,
  ⟨723, 64, 8, 6, 46⟩,
  ⟨723, 66, 6, 6, 76⟩,
  ⟨723, 80, 6, 6, 76⟩,
  ⟨723, 82, 6, 8, 90⟩,
  ⟨723, 128, 6, 8, 48⟩,
  ⟨723, 129, 6, 8, 74⟩,
  ⟨723, 130, 6, 8, 74⟩,
  ⟨723, 144, 6, 8, 74⟩,
  ⟨723, 145, 6, 8, 90⟩,
  ⟨723, 146, 6, 8, 88⟩,
  ⟨723, 192, 6, 8, 74⟩,
  ⟨723, 194, 6, 8, 90⟩,
  ⟨723, 208, 6, 8, 90⟩,
  ⟨723, 210, 6, 8, 96⟩,
  ⟨723, 512, 6, 8, 48⟩,
  ⟨723, 513, 6, 8, 74⟩,
  ⟨723, 514, 6, 8, 74⟩,
  ⟨723, 528, 6, 8, 74⟩,
  ⟨723, 529, 6, 8, 90⟩,
  ⟨723, 530, 6, 8, 88⟩,
  ⟨723, 576, 6, 8, 74⟩,
  ⟨723, 578, 6, 8, 90⟩,
  ⟨723, 592, 6, 8, 90⟩,
  ⟨723, 594, 6, 8, 96⟩,
  ⟨723, 640, 6, 8, 74⟩,
  ⟨723, 641, 4, 10, 86⟩,
  ⟨723, 642, 6, 10, 90⟩,
  ⟨723, 656, 6, 8, 90⟩,
  ⟨723, 657, 4, 10, 92⟩,
  ⟨723, 658, 6, 10, 94⟩,
  ⟨723, 704, 6, 10, 90⟩,
  ⟨723, 706, 4, 10, 96⟩,
  ⟨723, 720, 6, 10, 96⟩,
  ⟨723, 722, 6, 10, 92⟩,
  ⟨724, 4, 8, 6, 48⟩,
  ⟨724, 16, 8, 6, 46⟩,
  ⟨724, 20, 8, 6, 72⟩,
  ⟨724, 64, 8, 6, 48⟩,
  ⟨724, 68, 8, 6, 72⟩,
  ⟨724, 80, 8, 6, 72⟩,
  ⟨724, 84, 8, 8, 80⟩,
  ⟨724, 128, 8, 10, 46⟩,
  ⟨724, 132, 8, 10, 72⟩,
  ⟨724, 144, 8, 8, 72⟩,
  ⟨724, 148, 8, 10, 82⟩,
  ⟨724, 192, 8, 10, 72⟩,
  ⟨724, 196, 8, 10, 82⟩,
  ⟨724, 208, 8, 10, 82⟩,
  ⟨724, 212, 8, 10, 76⟩,
  ⟨724, 512, 8, 10, 46⟩,
  ⟨724, 516, 8, 10, 72⟩,
  ⟨724, 528, 8, 8, 72⟩,
  ⟨724, 532, 8, 10, 82⟩,
  ⟨724, 576, 8, 10, 72⟩,
  ⟨724, 580, 8, 10, 82⟩,
  ⟨724, 592, 8, 10, 82⟩,
  ⟨724, 596, 8, 10, 76⟩,
  ⟨724, 640, 6, 10, 64⟩,
  ⟨724, 644, 4, 10, 74⟩,
  ⟨724, 656, 6, 10, 74⟩,
  ⟨724, 660, 4, 10, 74⟩,
  ⟨724, 704, 4, 10, 74⟩,
  ⟨724, 708, 4, 10, 68⟩,
  ⟨724, 720, 4, 10, 74⟩,
  ⟨724, 724, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange723Keys : erdos1011PriceS10A6L7EdgeRange723Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange723Domain 723 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange723Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange723Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange723 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange723Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange723Keys erdos1011PriceS10A6L7EdgeRange723Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange723
