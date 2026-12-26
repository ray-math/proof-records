import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange725Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange725Table : List Erdos1011PriceWitness := [
  ⟨725, 1, 8, 6, 52⟩,
  ⟨725, 4, 8, 4, 50⟩,
  ⟨725, 5, 8, 6, 84⟩,
  ⟨725, 16, 8, 4, 50⟩,
  ⟨725, 17, 8, 6, 82⟩,
  ⟨725, 20, 8, 6, 80⟩,
  ⟨725, 21, 8, 6, 100⟩,
  ⟨725, 64, 8, 6, 52⟩,
  ⟨725, 68, 8, 6, 82⟩,
  ⟨725, 80, 8, 6, 84⟩,
  ⟨725, 84, 8, 6, 100⟩,
  ⟨725, 128, 8, 8, 52⟩,
  ⟨725, 129, 6, 8, 82⟩,
  ⟨725, 132, 6, 8, 82⟩,
  ⟨725, 133, 6, 8, 98⟩,
  ⟨725, 144, 6, 8, 82⟩,
  ⟨725, 145, 6, 8, 96⟩,
  ⟨725, 148, 6, 8, 96⟩,
  ⟨725, 149, 6, 8, 102⟩,
  ⟨725, 192, 6, 8, 82⟩,
  ⟨725, 196, 6, 8, 96⟩,
  ⟨725, 208, 6, 8, 98⟩,
  ⟨725, 212, 6, 8, 102⟩,
  ⟨725, 512, 8, 8, 52⟩,
  ⟨725, 513, 6, 8, 82⟩,
  ⟨725, 516, 6, 8, 82⟩,
  ⟨725, 517, 6, 8, 98⟩,
  ⟨725, 528, 6, 8, 82⟩,
  ⟨725, 529, 6, 8, 96⟩,
  ⟨725, 532, 6, 8, 96⟩,
  ⟨725, 533, 6, 8, 102⟩,
  ⟨725, 576, 6, 8, 82⟩,
  ⟨725, 580, 6, 8, 96⟩,
  ⟨725, 592, 6, 8, 98⟩,
  ⟨725, 596, 6, 8, 102⟩,
  ⟨725, 640, 6, 10, 74⟩,
  ⟨725, 641, 4, 10, 84⟩,
  ⟨725, 644, 4, 10, 90⟩,
  ⟨725, 645, 4, 10, 90⟩,
  ⟨725, 656, 4, 10, 90⟩,
  ⟨725, 657, 4, 10, 88⟩,
  ⟨725, 660, 4, 10, 94⟩,
  ⟨725, 661, 4, 10, 88⟩,
  ⟨725, 704, 4, 10, 84⟩,
  ⟨725, 708, 4, 10, 88⟩,
  ⟨725, 720, 4, 10, 90⟩,
  ⟨725, 724, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange725Keys : erdos1011PriceS10A6L7EdgeRange725Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange725Domain 725 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange725Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange725Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange725 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 726) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange725Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange725Keys erdos1011PriceS10A6L7EdgeRange725Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange725
