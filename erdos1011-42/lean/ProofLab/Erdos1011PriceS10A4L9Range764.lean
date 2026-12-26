import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range764Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range764Table : List Erdos1011PriceWitness := [
  ⟨764, 4, 4, 4, 38⟩,
  ⟨764, 8, 4, 4, 38⟩,
  ⟨764, 16, 4, 4, 38⟩,
  ⟨764, 20, 4, 6, 60⟩,
  ⟨764, 32, 4, 4, 38⟩,
  ⟨764, 36, 4, 6, 60⟩,
  ⟨764, 40, 4, 6, 60⟩,
  ⟨764, 64, 4, 4, 38⟩,
  ⟨764, 68, 4, 6, 60⟩,
  ⟨764, 72, 4, 6, 60⟩,
  ⟨764, 80, 4, 6, 60⟩,
  ⟨764, 84, 4, 6, 78⟩,
  ⟨764, 128, 4, 4, 38⟩,
  ⟨764, 132, 4, 4, 60⟩,
  ⟨764, 136, 4, 6, 60⟩,
  ⟨764, 144, 4, 6, 60⟩,
  ⟨764, 148, 4, 6, 76⟩,
  ⟨764, 160, 4, 6, 60⟩,
  ⟨764, 164, 4, 6, 76⟩,
  ⟨764, 168, 4, 6, 78⟩,
  ⟨764, 512, 4, 4, 38⟩,
  ⟨764, 516, 4, 6, 60⟩,
  ⟨764, 520, 4, 6, 60⟩,
  ⟨764, 528, 4, 6, 60⟩,
  ⟨764, 532, 4, 6, 78⟩,
  ⟨764, 544, 4, 6, 60⟩,
  ⟨764, 548, 4, 6, 78⟩,
  ⟨764, 552, 4, 8, 76⟩,
  ⟨764, 576, 4, 6, 60⟩,
  ⟨764, 580, 4, 6, 78⟩,
  ⟨764, 584, 3, 8, 76⟩,
  ⟨764, 592, 4, 8, 76⟩,
  ⟨764, 596, 3, 8, 84⟩,
  ⟨764, 640, 4, 6, 60⟩,
  ⟨764, 644, 4, 6, 76⟩,
  ⟨764, 648, 4, 6, 78⟩,
  ⟨764, 656, 4, 6, 78⟩,
  ⟨764, 660, 4, 8, 86⟩,
  ⟨764, 672, 4, 6, 78⟩,
  ⟨764, 676, 4, 8, 86⟩,
  ⟨764, 680, 3, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range764Keys : erdos1011PriceS10A4L9Range764Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range764Domain 764 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range764Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range764Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range764 {R J : Nat}
    (hR : 764 ≤ R ∧ R < 765) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range764Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range764Keys erdos1011PriceS10A4L9Range764Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range764
