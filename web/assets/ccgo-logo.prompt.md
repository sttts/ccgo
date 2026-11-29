# ccgo Gopher logo

`ccgo-logo.png` was generated with the built-in image generation tool in the
requested Stefan Slide felt-tip style, with a transparent background.

The original [Go Gopher design](https://go.dev/blog/gopher) is by Renée French,
licensed under [Creative Commons Attribution 4.0](https://creativecommons.org/licenses/by/4.0/).
The adaptation adds cyan marker hatching and a hand-drawn lambda cube held
in both paws. The Gopher's left paw (right in the image) grips the rear edge;
the other paw holds the front edge. The holding pose was edited with the
built-in image generation tool using the original logo as its reference.

## Visual references

- The [official Go Gopher outline](https://go.dev/doc/gopher/frontpage.png).
- The initial generated violet lambda cube.
- Stefan Slide's `geometry.png` and `bridge.png` for the felt-tip drawing style.

## Original prompt

```text
Use case: logo-brand. Recompose Image 1 into a square ccgo character logo: the CLASSIC GO GOPHER from Image 2 must now be the dominant main figure, wearing the lambda cube as a large emblem on its chest. Image 1 supplies the violet wireframe cube and blue lambda only; remove the cyan GO wordmark completely. Image 2 supplies the recognizable original Go Gopher by Renee French: tall rounded oval body, two huge close-set round white eyes with small black pupils, small side ears, little black oval nose, pale muzzle and two front teeth, tiny side arms and little feet. Images 3 and 4 are STYLE references only: match their confident rounded felt-tip outlines and broad, individually visible colored hatch strokes from Stefan Schimanski's overhead-transparency sketches. Draw ONE friendly front-facing full-body gopher, centered, filling 90 percent of the square. Give the gopher an indigo/near-black slightly imperfect pen contour, opaque white eyes and lit areas, sparse broad light-cyan/turquoise hatching on the body and muted orange paws/ear interiors. Keep enough open white area on the torso for a large, legible violet cube emblem with a vivid blue handwritten lowercase λ in its foreground face. The cube emblem should occupy around 55–60 percent of the torso width and sit clearly BELOW the face, directly on the chest; it must not obscure the eyes, muzzle or teeth. Keep the cube coherent, two offset squares connected at corresponding corners, with restrained rear-edge dashes, eight vertices and twelve edges; no GO wordmark. Keep character anatomy and logo silhouette simple, cheerful and instantly recognizable at small sizes. Transparent background OUTSIDE the character; opaque white inside eyes and lit body. Natural broad marker finish, some slivers of white between hatch strokes, not pencil scratching, not a glossy vector, no gradients, no 3D/plush render. No lettering except λ, no cape, clothing, props, badge frame, page heading, extra scene, watermark, paper rectangle or drop shadow.
```

## Holding-pose edit prompt

```text
Use case: precise-object-edit.
Asset type: an exploratory variant of the existing ccgo Gopher logo.
Input image 1 is the EDIT TARGET. Change the pose so the Gopher visibly holds the violet lambda cube with BOTH HANDS, as an object in front of its chest.
Preserve the recognizable character, face, eyes, nose, teeth, ears, feet, proportions, cyan marker hatching, orange paw accents, dark indigo felt-tip contours, violet wireframe cube, blue handwritten λ, small red upper-right cube vertex, and the overall hand-drawn overhead-transparency marker style.
Change only what is needed for the holding pose: bring both short arms inward from the sides, with clearly connected forearms reaching toward the cube. One little orange paw should visibly wrap around the cube's left vertical front edge and the other around its right vertical front edge, at about the middle of those edges. Small rounded paw/finger curves and natural edge occlusion should make the grip unambiguous. Do not leave the old outward-facing side paws in place; there are exactly two arms and two hands, plus the existing two feet.
Keep the cube centered below the mouth, in front of the torso, with the blue λ entirely legible. The cube may become slightly smaller only if needed to accommodate the arms; preserve its coherent eight-vertex twelve-edge geometry, with restrained dashed rear edges. Keep the Gopher the main figure and fully inside the frame.
Maintain the original transparent background outside the character and opaque white areas inside the body and eyes. No background rectangle, ground shadow, caption, new lettering, extra objects, human-style hands, glossy vector finish, or 3D rendering.
```

## Rear-grip correction prompt

```text
Use case: precise-object-edit.
The attached ccgo Gopher logo is the EDIT TARGET. Correct the holding pose by changing ONLY the arm on the RIGHT SIDE OF THE IMAGE (the Gopher's own LEFT arm). That right-of-image arm must reach BEHIND the cube and grip its BACK RIGHT vertical/depth edge. The arm and orange paw on the LEFT SIDE OF THE IMAGE must KEEP their current FRONT grip, completely unchanged.
The cube has a visible right side plane, between its front-right vertical edge and its rear-right vertical edge. Move the right-of-image paw away from the front-right vertical edge toward that REAR edge, so the forearm and much of the paw are behind the cube's right side, with just the curved orange fingers peeking around its outer rear-right edge. Use clear natural occlusion: cube in front of that arm/palm. The left-of-image paw remains in front on the front-left edge. This asymmetric front/back hold should read naturally.
Do not add or duplicate arms, hands or fingers. Exactly two arms and two hands plus the existing two feet. Keep the violet cube's coherent eight-vertex twelve-edge geometry and its position and size; preserve its dashed hidden edges, blue λ and red upper-right vertex.
Preserve everything else: the same classic Gopher face, huge eyes, ears, nose, muzzle, teeth, body proportions, feet, cyan hatching, orange accents, dark indigo felt-tip contours and hand-drawn overhead-transparency style. Keep λ unobstructed.
Genuinely transparent background outside the character; opaque white inside body and eyes. No new text, objects, background rectangle, shadow or style change.
```
