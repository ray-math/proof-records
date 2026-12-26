import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange726Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange726Table : List Erdos1011PriceWitness := [
  ⟨726, 2, 8, 6, 52⟩,
  ⟨726, 4, 8, 6, 52⟩,
  ⟨726, 16, 8, 4, 50⟩,
  ⟨726, 18, 8, 6, 82⟩,
  ⟨726, 20, 8, 6, 84⟩,
  ⟨726, 64, 8, 4, 50⟩,
  ⟨726, 66, 8, 6, 84⟩,
  ⟨726, 68, 8, 6, 82⟩,
  ⟨726, 80, 8, 6, 80⟩,
  ⟨726, 82, 8, 6, 100⟩,
  ⟨726, 84, 8, 6, 100⟩,
  ⟨726, 128, 8, 8, 52⟩,
  ⟨726, 130, 6, 8, 82⟩,
  ⟨726, 132, 6, 8, 82⟩,
  ⟨726, 144, 6, 8, 82⟩,
  ⟨726, 146, 6, 8, 96⟩,
  ⟨726, 148, 6, 8, 98⟩,
  ⟨726, 192, 6, 8, 82⟩,
  ⟨726, 194, 6, 8, 98⟩,
  ⟨726, 196, 6, 8, 96⟩,
  ⟨726, 208, 6, 8, 96⟩,
  ⟨726, 210, 6, 8, 102⟩,
  ⟨726, 212, 6, 8, 102⟩,
  ⟨726, 512, 8, 8, 52⟩,
  ⟨726, 514, 6, 8, 82⟩,
  ⟨726, 516, 6, 8, 82⟩,
  ⟨726, 528, 6, 8, 82⟩,
  ⟨726, 530, 6, 8, 96⟩,
  ⟨726, 532, 6, 8, 98⟩,
  ⟨726, 576, 6, 8, 82⟩,
  ⟨726, 578, 6, 8, 98⟩,
  ⟨726, 580, 6, 8, 96⟩,
  ⟨726, 592, 6, 8, 96⟩,
  ⟨726, 594, 6, 8, 102⟩,
  ⟨726, 596, 6, 8, 102⟩,
  ⟨726, 640, 6, 10, 74⟩,
  ⟨726, 642, 4, 10, 84⟩,
  ⟨726, 644, 4, 10, 84⟩,
  ⟨726, 656, 4, 10, 90⟩,
  ⟨726, 658, 4, 10, 88⟩,
  ⟨726, 660, 4, 10, 90⟩,
  ⟨726, 704, 4, 10, 90⟩,
  ⟨726, 706, 4, 10, 90⟩,
  ⟨726, 708, 4, 10, 88⟩,
  ⟨726, 720, 4, 10, 94⟩,
  ⟨726, 722, 4, 10, 88⟩,
  ⟨726, 724, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange726Keys : erdos1011PriceS10A6L7EdgeRange726Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange726Domain 726 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange726Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange726Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange726 {R J : Nat}
    (hR : 726 ≤ R ∧ R < 727) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange726Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange726Keys erdos1011PriceS10A6L7EdgeRange726Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange726
