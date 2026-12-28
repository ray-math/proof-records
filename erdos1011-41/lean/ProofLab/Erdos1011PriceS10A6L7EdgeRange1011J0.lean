import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1011J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 784))
def erdos1011PriceS10A6L7EdgeRange1011J0Table : List Erdos1011PriceWitness := [
  ⟨1011, 1, 4, 4, 32⟩,
  ⟨1011, 2, 4, 2, 32⟩,
  ⟨1011, 16, 4, 2, 32⟩,
  ⟨1011, 17, 3, 5, 58⟩,
  ⟨1011, 18, 3, 4, 56⟩,
  ⟨1011, 32, 4, 4, 32⟩,
  ⟨1011, 33, 3, 5, 58⟩,
  ⟨1011, 34, 3, 5, 58⟩,
  ⟨1011, 64, 4, 4, 32⟩,
  ⟨1011, 66, 3, 5, 58⟩,
  ⟨1011, 80, 3, 5, 58⟩,
  ⟨1011, 82, 3, 5, 73⟩,
  ⟨1011, 128, 4, 4, 32⟩,
  ⟨1011, 129, 3, 5, 58⟩,
  ⟨1011, 130, 3, 5, 58⟩,
  ⟨1011, 144, 3, 5, 58⟩,
  ⟨1011, 145, 3, 6, 76⟩,
  ⟨1011, 146, 3, 5, 73⟩,
  ⟨1011, 160, 3, 5, 58⟩,
  ⟨1011, 161, 3, 7, 76⟩,
  ⟨1011, 162, 3, 6, 76⟩,
  ⟨1011, 192, 3, 5, 58⟩,
  ⟨1011, 194, 3, 6, 76⟩,
  ⟨1011, 208, 3, 6, 76⟩,
  ⟨1011, 210, 3, 7, 87⟩,
  ⟨1011, 256, 4, 4, 32⟩,
  ⟨1011, 257, 3, 5, 58⟩,
  ⟨1011, 258, 3, 5, 58⟩,
  ⟨1011, 272, 3, 5, 58⟩,
  ⟨1011, 273, 3, 6, 76⟩,
  ⟨1011, 274, 3, 5, 73⟩,
  ⟨1011, 288, 3, 5, 58⟩,
  ⟨1011, 289, 3, 7, 76⟩,
  ⟨1011, 290, 3, 6, 76⟩,
  ⟨1011, 320, 3, 5, 58⟩,
  ⟨1011, 322, 3, 6, 76⟩,
  ⟨1011, 336, 3, 6, 76⟩,
  ⟨1011, 338, 3, 7, 87⟩,
  ⟨1011, 384, 3, 5, 58⟩,
  ⟨1011, 385, 3, 7, 76⟩,
  ⟨1011, 386, 3, 7, 76⟩,
  ⟨1011, 400, 3, 7, 76⟩,
  ⟨1011, 401, 3, 8, 90⟩,
  ⟨1011, 402, 3, 7, 87⟩,
  ⟨1011, 416, 3, 7, 76⟩,
  ⟨1011, 417, 3, 8, 92⟩,
  ⟨1011, 418, 3, 8, 90⟩,
  ⟨1011, 448, 3, 7, 76⟩,
  ⟨1011, 450, 3, 8, 90⟩,
  ⟨1011, 464, 3, 8, 90⟩,
  ⟨1011, 466, 3, 9, 99⟩,
  ⟨1011, 512, 4, 4, 32⟩,
  ⟨1011, 513, 3, 5, 58⟩,
  ⟨1011, 514, 3, 5, 58⟩,
  ⟨1011, 528, 3, 5, 58⟩,
  ⟨1011, 529, 3, 6, 76⟩,
  ⟨1011, 530, 3, 5, 73⟩,
  ⟨1011, 544, 3, 5, 58⟩,
  ⟨1011, 545, 3, 7, 76⟩,
  ⟨1011, 546, 3, 6, 76⟩,
  ⟨1011, 576, 3, 5, 58⟩,
  ⟨1011, 578, 3, 6, 76⟩,
  ⟨1011, 592, 3, 6, 76⟩,
  ⟨1011, 594, 3, 7, 87⟩,
  ⟨1011, 640, 3, 5, 58⟩,
  ⟨1011, 641, 3, 7, 76⟩,
  ⟨1011, 642, 3, 7, 76⟩,
  ⟨1011, 656, 3, 7, 76⟩,
  ⟨1011, 657, 3, 8, 90⟩,
  ⟨1011, 658, 3, 7, 87⟩,
  ⟨1011, 672, 3, 7, 76⟩,
  ⟨1011, 673, 3, 8, 92⟩,
  ⟨1011, 674, 3, 8, 90⟩,
  ⟨1011, 704, 3, 7, 76⟩,
  ⟨1011, 706, 3, 8, 90⟩,
  ⟨1011, 720, 3, 8, 90⟩,
  ⟨1011, 722, 3, 9, 99⟩,
  ⟨1011, 768, 3, 5, 58⟩,
  ⟨1011, 769, 3, 7, 76⟩,
  ⟨1011, 770, 3, 7, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange1011J0Keys : erdos1011PriceS10A6L7EdgeRange1011J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1011J0Domain 1011 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1011J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1011J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1011J0 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 784)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1011J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1011J0Keys erdos1011PriceS10A6L7EdgeRange1011J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1011J0
